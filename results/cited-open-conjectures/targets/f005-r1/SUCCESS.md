Verifier confirmed a counterexample.

CONSTRUCTION:
On vertices 0 through 9 take all subsets of the following 14 tetrahedra, labeled for the certificate: A=0127, B=0257, C=1237, D=0258, E=1367, F=0568, G=1368, H=0368, I=1568, J=0348, K=1569, L=0349, M=1459, N=3459. Each digit denotes one vertex.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"The complex is pure and normal of dimension 3, with fd = 1. Its facets 0127 and 3459 are at dual distance 7, exceeding the Hirsch bound n − d = 10 − 4 = 6.","certificate":"Facets A through N, in order: 0127, 0257, 1237, 0258, 1367, 0568, 1368, 0368, 1568, 0348, 1569, 0349, 1459, 3459. Enumerating their subsets gives face counts (1,10,37,40,14) by cardinality. For each of the 102 faces, including the empty face, the facets containing it induce exactly one connected component. Enumerating minimal nonfaces in each link found none of size ≥3 in any of the 101 nonempty-face links. The empty-face link has minimal nonface 013: its edges 01, 03, 13 occur in A, J, C respectively. Thus fd = 1. Triple intersections give exactly the cycle A-B-D-F-H-J-L-N-M-K-I-G-E-C-A plus edges FI and GH. Breadth-first layers from A are A | BC | DE | FG | HI | JK | LM | N, proving dist(A,N) = 7. The spanning 14-cycle bounds every distance by 7, so the diameter is exactly 7."}

