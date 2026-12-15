"""Run the two finite checks in PROOF.md and DEGREE5.md with Python 3.10+."""
from itertools import combinations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


def six(x):
    a, b, c, d, e, h = [(x >> j) & 1 for j in range(6)]
    s = (b ^ c) & (d ^ h)
    t = a & (b ^ s)
    u = (c ^ s) & d
    return (e ^ u) & (h ^ t ^ u)


def hyperplanes(table):
    """Exhaust every affine hyperplane and every nonzero direction in it."""
    checked = 0
    for normal in range(1, 64):
        for side in (0, 1):
            flat = [x for x in range(64) if (normal & x).bit_count() % 2 == side]
            require(len(flat) == 32, 'wrong hyperplane size')
            for v in range(1, 64):
                if (normal & v).bit_count() % 2:
                    continue
                values = {table[x] ^ table[x ^ v] for x in flat}
                require(values == {0, 1}, ('constant derivative', normal, side, v))
                checked += 1
    require(checked == 3906, 'incomplete hyperplane enumeration')
    return checked


def check_six():
    table = [six(x) for x in range(64)]
    bits = sum(bit << i for i, bit in enumerate(table))
    require(bits == 0x075f800020884c00, 'circuit and published table differ')
    print(f'6 inputs: table {bits:016x}, {hyperplanes(table)} hyperplane-direction pairs')
    coeffs = table.copy()
    for i in range(6):
        for mask in range(64):
            if mask & (1 << i):
                coeffs[mask] ^= coeffs[mask ^ (1 << i)]
    degree = max(mask.bit_count() for mask, bit in enumerate(coeffs) if bit)
    require(degree == 4, 'degree changed')
    print('6 inputs: degree 4, property H at d=5, cut bound 4, circuit cost 4')


P = 29
K = 13
FIXED = frozenset((28, 0, 1, 2, 3, 4))
BLOCKS = ((7, 8), (10, 11), (13, 14), (15, 16, 17), (18, 19), (21, 22), (24, 25))


def check_blocks(blocks):
    require(len(blocks) == 7 and all(blocks), 'expected seven nonempty blocks')
    indices = list(FIXED) + [i for block in blocks for i in block]
    require(len(indices) == len(set(indices)) and all(0 <= i < P for i in indices),
            'indices overlap or are out of range')
    # Rank witnesses are computed afresh. Each progression gives K independent rows.
    progressions = [{(a + j*h) % P for j in range(K)}
                    for a in range(P) for h in range(1, P)]
    minima = []
    for count in range(len(blocks) + 1):
        minimum = K
        for family in combinations(blocks, count):
            union = FIXED.union(*family)
            best = max(len(union & progression) for progression in progressions)
            require(best >= len(FIXED) + count, ('rank witness missing', family))
            minimum = min(minimum, best)
        minima.append(minimum)
    choices = 0
    for reps in product(*blocks):
        selected = {4, 28, *reps}
        # Terms of Tr(c y^15) use the 29 cyclic intervals of length four.
        disjoint = [i for i in range(P)
                    if all((i+j) % P not in selected for j in range(4))]
        require(disjoint == [0], ('trace term not isolated', reps))
        require(len(selected) + 4 == K, 'wrong number of rows')
        choices += 1
    return minima, choices


def check_trace():
    # For the optional polynomial-basis example check X^(2^29) = X mod g.
    g = (1 << P) | (1 << 2) | 1
    t = 2
    for _ in range(P):
        t = sum(((t >> i) & 1) << (2*i) for i in range(P))
        while t.bit_length() > P:
            t ^= g << (t.bit_length() - P - 1)
    require(t == 2 and (g & 1) and g.bit_count() % 2, 'bad field modulus')
    minima, choices = check_blocks(BLOCKS)
    require(choices == 192, 'missing choices')
    print('29 inputs: modulus OK, 128 subfamilies, rank witnesses', minima)
    print(f'29 inputs: {choices} representative choices, {P * choices} cyclic windows')
    print('29 inputs: d=14 gives cut bound', P - (K+1) + (P+1)//2)


if __name__ == '__main__':
    check_six()
    check_trace()
    print('Finite checks passed. The general implications are proved in the notes.')
