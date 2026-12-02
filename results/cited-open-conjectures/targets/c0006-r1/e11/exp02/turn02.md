```python
from itertools import combinations
from math import comb

bits = "000000000000000000001111110000000000000000101101111000000000010111101100011000000000000111011001110000101010111101100001110101010111101100000010101010000100111111010101000010011111101010111101100000101010000100111101010111101100000101000010011110101111011000001000010011100111101100000000100111000010011000010011000100100001100000010000000000000000000"
V = range(1, 28)
pairs = list(combinations(V, 2))
assert len(bits) == len(pairs) == 351
R = [[False] * 28 for _ in range(28)]
for (u, v), bit in zip(pairs, bits, strict=True):
    R[u][v] = R[v][u] = bit == "1"
B = [[u != v and not R[u][v] for v in range(28)] for u in range(28)]

triangles = sum(R[a][b] and R[b][c] and R[c][a] for a,b,c in combinations(V, 3))
# Direct subset enumeration, independent of both SAT and the suffix DP.
def count_ap12():
    tested = copies = 0
    for a,b,c,d,e,f,g,h,i,j,k,l in combinations(V, 12):
        tested += 1
        if (B[a][l] and B[l][b] and B[b][k] and B[k][c] and B[c][j]
            and B[j][d] and B[d][i] and B[i][e] and B[e][h]
            and B[h][f] and B[f][g]):
            copies += 1
    return tested, copies

tested, copies = count_ap12()
degrees = [sum(R[v]) for v in V]
neighbours = [v for v in V if R[6][v]]
unsaturated = sum(B[u][v] and not any(R[u][w] and R[v][w] for w in V)
                  for u,v in pairs)
hexword = format(int(bits, 2), "088x")
assert format(int(hexword, 16), "0351b") == bits
print("lex red bits as hex (decode to exactly 351 bits):", hexword)
print("red triangles / triples:", triangles, "/", comb(27, 3))
print("blue AP12 / 12-subsets:", copies, "/", tested)
print("red, blue edges:", sum(degrees)//2, bits.count("0"))
print("maximum red degree:", max(degrees), "red neighbours of vertex 6:", neighbours)
print("unsaturated blue pairs:", unsaturated)
assert tested == comb(27, 12) and (triangles, copies, unsaturated) == (0, 0, 0)
assert len(neighbours) == max(degrees) == 11 and sum(degrees) == 272
```
