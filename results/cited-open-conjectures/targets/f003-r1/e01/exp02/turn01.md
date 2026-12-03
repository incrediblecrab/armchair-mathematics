```python
from collections import deque
import numpy as np

def test(name, degree, modulus, U, weights, expected_class_size):
    q = 1 << degree
    n = len(U)

    def field_mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return v

    M = np.array([[field_mul(a, b) for b in range(q)] for a in range(q)],
                 dtype=np.uint8)
    sq = M.diagonal()
    powers = [1]
    for _ in range(q - 2):
        powers.append(field_mul(powers[-1], 2))
    assert len(set(powers)) == q - 1
    reciprocals = [0] + [int(np.flatnonzero(M[a] == 1)[0]) for a in range(1, q)]

    I = np.eye(n, dtype=np.uint8)

    def mul(A, B):
        return np.bitwise_xor.reduce(M[A[:, :, None], B[None, :, :]], axis=1)

    def inv(A):
        R = np.concatenate((A, I), axis=1)
        for j in range(n):
            k = next(i for i in range(j, n) if R[i, j])
            R[[j, k]] = R[[k, j]]
            R[j] = M[reciprocals[R[j, j]], R[j]]
            for i in range(n):
                if i != j and R[i, j]:
                    R[i] ^= M[R[i, j], R[j]]
        assert np.array_equal(R[:, :n], I)
        return R[:, n:]

    U = np.array(U, dtype=np.uint8)
    D = np.diag(np.array([powers[k % (q - 1)] for k in weights], dtype=np.uint8))
    J = I[::-1]
    gens = {"U": U, "D": D, "J": J, "u": inv(U), "d": inv(D)}
    steps = [(s, g, sq[inv(g)]) for s, g in gens.items()]

    # A represents AF. Conjugation by g sends A to g A F(g^{-1}).
    words = {I.tobytes(): ""}
    queue = deque([I])
    while queue:
        A = queue.popleft()
        word = words[A.tobytes()]
        for s, g, right in steps:
            B = mul(mul(g, A), right)
            key = B.tobytes()
            if key not in words:
                words[key] = s + word
                queue.append(B)
    assert len(words) == expected_class_size
    print(name, "class size:", len(words))

    def matrix(key):
        return np.frombuffer(key, dtype=np.uint8).reshape(n, n)

    def word_matrix(word):
        g = I
        for s in word:
            g = mul(g, gens[s])
        return g

    def twist(g):
        return mul(g, sq[inv(g)])

    seen = {}
    for trial, key in enumerate(words, 1):
        A = matrix(key)
        # L_F(AF) = (AF) F (AF)^{-1} = (A F(A^{-1})) F.
        out = twist(A).tobytes()
        assert out in words
        if out in seen:
            first = seen[out]
            assert first != key
            print("First repeated row value at input", trial)
            for label, src in (("y", first), ("z", key)):
                g = word_matrix(words[src])
                assert np.array_equal(twist(g), matrix(src))
                print(label, "conjugator word:", words[src] or "I",
                      "coefficient matrix:", matrix(src).tolist())
            H = mul(inv(matrix(first)), A)
            assert np.array_equal(H, sq[H]) and not np.array_equal(H, I)
            print("A_y^{-1} A_z =", H.tolist())
            print("Common output coefficient matrix:", matrix(out).tolist())
            return
        seen[out] = key
    raise AssertionError("No row collision")

# Field elements use polynomial-basis bits; 2 represents the residue of X.
# U, D, J are Suzuki root, torus, and Weyl generators; likewise for SL_2.
test("Sz(8)", 3, 0b1011,
     [[1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 1, 0], [1, 0, 1, 1]],
     [5, 1, -1, -5], 1456)
test("PSL2(32)", 5, 0b100101, [[1, 0], [1, 1]], [1, -1], 5456)
```
