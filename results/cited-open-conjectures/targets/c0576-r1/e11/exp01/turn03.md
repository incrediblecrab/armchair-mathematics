```python
from itertools import combinations, product
import sympy as S

# Certify a volume lower bound using distinct point masses on the two cosets.
E = range(8)
lines = list(combinations(E, 2))
planes = sorted({tuple(sorted((p, p^i, p^j, p^i^j)))
                 for p in E for i,j in combinations(range(1,8), 2)})
edges = list(combinations(range(4), 2))
a, mass = S.symbols("a m")
x = [S.symbols("x0:3"), S.symbols("y0:3")]
h = S.symbols("h g")
o, G = S.symbols("o0:4"), S.symbols("G0:6")
def C2(t): return t*(t-1)/2
def C3(t): return t*(t-1)*(t-2)/6
b, c = {}, {}
for L in lines:
    v = L[0]^L[1]
    b[L] = x[L[0]//4][v-1] if v<4 else o[v-4]
for H in planes:
    W = {p^H[0] for p in H}
    c[H] = (h[H[0]//4] if max(W)<4 else
            G[edges.index(tuple(sorted(p-4 for p in W if p>=4)))])
inside = {H:[L for L in lines if set(L)<=set(H)] for H in planes}
d = {L:a+2*b[L]-sum(c[H] for H in planes if L in inside[H]) for L in lines}
area = {H:c[H]**2-sum(b[L]**2 for L in inside[H]) for H in planes}
V = a**3-sum(z**3 for z in c.values())+sum(2*b[L]**3-3*d[L]*b[L]**2 for L in lines)
P = C3(a-1)-sum(C3(z) for z in c.values())+sum((1-d[L])*C2(b[L])+2*C3(b[L]) for L in lines)
Q, T, B = [], [], []
for p in (0,4):
    Q.append(a-sum(b[L] for L in lines if p in L))
    T.append([c[H]-sum(b[L] for L in inside[H] if p in L) for H in planes if p in H])
    B.append(Q[-1]**2-sum(t**2 for t in T[-1]))
mu = [mass/4]*4+[(a-mass)/4]*4
def weight(F): return sum(mu[p] for p in F)
vsplit = mass*B[0]+(a-mass)*B[1]+sum(
    (weight(L)-b[L])*2*b[L]*d[L] for L in lines)+sum(
    (weight(H)-c[H])*area[H] for H in planes)
corr = V-3*sum(B)+3*a+4*sum(Q)-6-2*sum(map(sum,T))
r1, r2 = S.expand(V-vsplit), S.expand(6*P-corr)
assert (r1,r2)==(0,0)
print("Two-coset mass decomposition of V, correction identity for 6P:",r1,r2)

# A tall plane h=a-D with D=0,1,2 has G_e=x_color+k_e.
# Each paired sum k_e+k_f <= D by its tall-side line cut.
# Enumerate the finite residual pattern even though x,a are unbounded.
z, k, l, D = S.symbols("z k l D")
local = -2*(C3(z+k)+C3(z+l))+2*((1-D+k+l)*C2(z)+2*C3(z))
simplified = 2*(1-D)*C2(z)-2*((C2(k)+C2(l))*z+C3(k)+C3(l))
assert S.expand(local-simplified)==0
color = [(j^q)-1 for j,q in edges]
pairs = [[e for e,v in enumerate(color) if v==i] for i in range(3)]
for gap in range(3):
    patterns = outer2 = 0
    for os in product(range(gap+1), repeat=4):
        if sum(os)>gap: continue
        low = [os[j]+os[q] for j,q in edges]
        opts = [[(i,j) for i in range(low[e],gap+1)
                 for j in range(low[f],gap+1-i)] for e,f in pairs]
        for triple in product(*opts):
            ks = [0]*6
            for (e,f),(i,j) in zip(pairs,triple):
                ks[e],ks[f]=i,j
            marks = [sum(kv==2 for kv in ts) for ts in triple]
            assert max(marks)<=1
            if gap<2: assert not any(marks)
            if 2 in os:
                v=os.index(2)
                assert all(ks[e]==2*int(v in edge) for e,edge in enumerate(edges))
                outer2+=1
            patterns+=1
    print("gap, labeled residual patterns, patterns with o_j=2:", gap,patterns,outer2)

# Directly evaluate the saturated-face V, using the original 28-line polynomial.
sat={h[0]:a,h[1]:0,**dict.fromkeys(x[1]+o,0)}
sat.update({G[e]:x[0][i] for e,i in enumerate(color)})
r3=S.expand(V.subs(sat,simultaneous=True))
assert r3==0
print("Saturated-face V:",r3)
```
