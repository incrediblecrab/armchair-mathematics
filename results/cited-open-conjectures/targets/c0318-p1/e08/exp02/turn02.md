```python
from math import comb
from fractions import Fraction

K = 24
J = 8*K + 4
C = [comb(2*j, j)//(j+1) for j in range(J+1)]
# H[s][j] = M_j(f^s), needed only for j >= 3s.
H = [C]
for s in range(1, 2*K+1):
    h = H[-1]
    H.append([0]*(3*s) + [h[j]-2*h[j-1]+h[j-2]-2*h[j-3]
                           for j in range(3*s, J+1)])

def counts(a, b):
    N = 4*(a+b)+3
    def D(s):
        return C[N+1-3*s]-C[N-3*s]
    return (C[N], H[a][N]+H[b][N]-H[a+b][N], D(a)+D(b)-D(a+b))

print("a b n star lost all_eligible_outsiders guaranteed_deficit", flush=True)
for a, b in [(3,3), (3,4), (4,4)]:
    S, L, U = counts(a,b)
    print(a,b,4*(a+b)+6,S,L,U,L-U, flush=True)

# Independent count in the smallest admissible polygon, by splitting at
# the triangle incident to (i,j). A forced chord excludes all its crossers.
def cross(e, q):
    i,j = e
    u,v = q
    return i<u<j<v or u<i<v<j

def polygon(n, force, ban):
    t = [[0]*n for _ in range(n)]
    for i in range(n-1):
        t[i][i+1] = 1
    for g in range(2,n):
        for i in range(n-g):
            j = i+g
            if (i,j) not in ban and not any(cross((i,j),q) for q in force):
                t[i][j] = sum(t[i][k]*t[k][j] for k in range(i+1,j))
    return t[0][-1]

def pool(starts):
    return {q for u in starts for q in ((u,u+2),(u+2,u+4),(u,u+4))}

e = {(0,2)}
A, B = pool((4,8,12)), pool((16,20,24))
S = polygon(30,e,set())
L = polygon(30,e,A)+polygon(30,e,B)-polygon(30,e,A|B)
U = polygon(30,A,e)+polygon(30,B,e)-polygon(30,A|B,e)
assert (S,L,U) == counts(3,3)
block = {(u+i,u+i+2) for u in (4,8,12) for i in (1,3)}
assert all(any(cross(q,h) for h in block) for q in A)
print("independent polygon DP:", S,L,U, "shifted-ear loss subset:", polygon(30,e|block,set()))

least = None
pairs = 0
for a in range(3,K+1):
    for b in range(a,K+1):
        N = 4*(a+b)+3
        S,L,U = counts(a,b)
        assert L >= C[N-2*a] > 6*C[N-3*a] > U > 0
        row = (Fraction(L,U),a,b)
        least = row if least is None else min(least,row)
        pairs += 1
print("grid size and minimum (lost/eligible, a, b):",pairs,*least)
print("balanced k, successive loss/star and eligible/star ratios (floored millionths):")
for k in (3,8,16,23):
    S,L,U = counts(k,k)
    s,l,u = counts(k+1,k+1)
    print(k,10**6*l*S//(s*L),10**6*u*S//(s*U))
```
