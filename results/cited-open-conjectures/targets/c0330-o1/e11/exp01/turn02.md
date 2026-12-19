```python
from math import comb
from collections import Counter
import networkx as nx
import sympy as sp

# W=A∩B, X=A\B, Y=B\A, S=V\(A∪B). Check the edge
# partition coefficient separately for every unordered pair of regions.
for v in range(4):
    for w in range(v, 4):
        inc_W = int(v == 0 or w == 0)
        cross = int((v,w) == (1,2))
        inside_A_copy = int(v in (2,3) and w in (2,3))
        inside_B_copy = int(v in (1,3) and w in (1,3))
        inside_S = int(v == w == 3)
        assert inc_W + cross + inside_A_copy + inside_B_copy - inside_S == 1

# Exact slack decompositions for arbitrary repairs. g is the unused
# degree budget on W; a,b are the two absent-chord counts with a<=b.
g,a,b,eS,z,L,i,d,p = sp.symbols("g a b eS z L i d p")
u,v,h,H0,H2,Q0,Q2 = sp.symbols("u v h H0 H2 Q0 Q2")
# u,v,h: present chords with respectively 0,1,2 ends in I.
# H0,H2: total slots of the corresponding types; L=a+u+v+h.
Z = g+a+b+eS+z
first_parts = [g, b, z, eS-u, a-(H0-u), H0-Q0]
second_parts = [g, eS-u, z+i*(d-p)-(v+2*h),
                b-a, a-(H2-h), H2-Q2]
assert sp.expand(Z-Q0-sum(first_parts)) == 0
assert sp.expand((Z-(L+Q2-(d-p)*i)-sum(second_parts)).subs(L,a+u+v+h)) == 0
print("Both slack identities verified, all 10 region-pair coefficients verified.")

# Compute exactly how many entries a p-by-p cross graph must omit
# to have NO edge joining two degrees >T. Enumerate the two high-set
# sizes; permuting within a bank makes their labels immaterial.
def min_absent_without_high_edge(p,T):
    best = 0
    for nl in range(p+1):
        for nr in range(nl,p+1):
            N = nx.DiGraph()
            for l in range(p):
                N.add_edge("s", l, capacity=p if l<nl else T)
            for r in range(p):
                N.add_edge(p+r, "t", capacity=p if r<nr else T)
            for l in range(p):
                for r in range(p):
                    if l>=nl or r>=nr:
                        N.add_edge(l,p+r,capacity=1)
            best = max(best, nx.maximum_flow_value(N,"s","t"))
    return p*p-best

from functools import cache
min_absent_without_high_edge = cache(min_absent_without_high_edge)

rows = {5:[(11,7),(12,8),(13,8)],
        6:[(13,8),(14,9),(15,9),(15,10),(16,11),(17,10),(17,11)],
        7:[(14,9),(15,10),(16,11),(17,11)]}
def q(i):
    return comb(max(i-1,0),2)

for k,group in rows.items():
    counts = Counter()
    for m,d in group:
        o,L = m-k, q(k)
        c = (m+4)//6 if k==5 else m//(10 if k==6 else 14)
        D0 = comb(m-1,2)+c
        lam = o*d+L+1-D0
        def Z0(p):
            return (o-p)*d+p*p+2*(L+1)-D0
        allowed = {0}
        for p in range(1,o+1):
            if (p*(d-p) <= L-q(max(k-p,0))+1+lam and
                any(Z0(p) >= L+q(i)-(d-p)*i for i in range(k+1))):
                allowed.add(p)
        r = 0
        while r+1 in allowed:
            r += 1
        far = sorted(p for p in allowed if p>r)
        counts.update(tested=o, rejected=o+1-len(allowed), small=r, large=len(far))
        for p in far:
            P = far[0]
            T = k-1+o-P
            zcrit = min_absent_without_high_edge(p,T)
            gap = (p-T)*(T+1)-Z0(p)
            assert p>T and gap>0 and zcrit>Z0(p)
            pairs = set()
            # The SAME C has exactly w,x,y vertices in W,X,Y; its other
            # o-w-x-y vertices lie outside both A and B. Use only necessary
            # constraints, including that both repaired endpoints are in the copy.
            for w in range(o-p+1):
                for x in range(p):
                    for y in range(p):
                        if w+x+y>o or min(x,y)<T+1-(k-1):
                            continue
                        ac,bc = o-w-x,o-w-y
                        assert max(ac,bc)<P and ac+bc>=p
                        pairs.add((ac,bc))
            joint = [(ac,bc) for ac,bc in pairs if ac in allowed and bc in allowed]
            assert not joint
            print((k,m,d,p), "Z, threshold, exact min omissions to avoid high-high, joint survivors:",
                  Z0(p),(p-T)*(T+1),zcrit,len(joint))
        u = d-k+1-r
        # Minimize the summed incident-repair lower bound over j.
        bound = min(o*u+j+(o-j)*u for j in range(o+1))
        assert u>=2 and bound==o*(u+1) and bound>2*lam
        print((k,m,d), "all-close contradiction margin:",bound-2*lam)
    print("k =",k,dict(counts))
```
