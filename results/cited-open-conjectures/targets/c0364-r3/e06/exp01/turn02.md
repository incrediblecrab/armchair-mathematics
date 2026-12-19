```python
from itertools import combinations
from collections import Counter
import sympy as S

# Axial coordinates with the two coordinate axes at 60 degrees.
dirs = ((1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1))
def grid(n):
    return [(i,k-i) for k in range(n+1) for i in range(k+1)]
def plus(a,b):
    return (a[0]+b[0], a[1]+b[1])
def edge(a,b):
    return tuple(sorted((a,b)))
def neighbors(a,b):
    return (a[0]-b[0],a[1]-b[1]) in dirs
def triangles(n):
    return [t for t in combinations(grid(n),3)
            if all(neighbors(a,b) for a,b in combinations(t,2))]
def rhombi(n):
    # The common edge of adjacent unit triangles joins the obtuse vertices.
    side = {}
    for tri in triangles(n):
        for a,b in combinations(tri,2):
            side.setdefault(edge(a,b),[]).append(next(c for c in tri if c not in (a,b)))
    return [(a,b,*opp) for (a,b),opp in side.items() if len(opp)==2]
def slack(q,H):
    a,b,c,d=q
    return S.expand(H[a]+H[b]-H[c]-H[d])

O=(1,1)
T=triangles(3)
E=sorted({edge(a,b) for tri in T for a,b in combinations(tri,2)})
def boundary_edge(e):
    (i,j),(k,l)=e
    return i==k==0 or j==l==0 or i+j==k+l==3

# D_ab = 2 H(a+b) - H(2a) - H(2b). On each coarse triangle,
# D_ab = s_a+s_b, where s_a,s_b are nonnegative fine rhombus slacks.
F={p:S.Symbol("f%d%d"%p) for p in grid(6)}
def defect(a,b):
    return 2*F[plus(a,b)]-F[plus(a,a)]-F[plus(b,b)]
fine=rhombi(6)
fine_forms={slack(q,F) for q in fine}
for a,b,c in T:
    sa=F[plus(a,b)]+F[plus(a,c)]-F[plus(a,a)]-F[plus(b,c)]
    sb=F[plus(b,a)]+F[plus(b,c)]-F[plus(b,b)]-F[plus(a,c)]
    sc=F[plus(c,a)]+F[plus(c,b)]-F[plus(c,c)]-F[plus(a,b)]
    assert all(S.expand(f) in fine_forms for f in (sa,sb,sc))
    assert all(S.expand(u+v-w)==0 for u,v,w in
               [(sa,sb,defect(a,b)),(sb,sc,defect(b,c)),(sc,sa,defect(c,a))])

# Repeated boundary kills boundary defects. Two zero defects in one
# triangle kill the third; one zero defect makes the other two equal.
zero={e for e in E if boundary_edge(e)}
init=len(zero)
while True:
    old=len(zero)
    for tri in T:
        es={edge(a,b) for a,b in combinations(tri,2)}
        if len(es&zero)>=2: zero.update(es)
    if len(zero)==old: break
radial=set(E)-zero
assert radial=={e for e in E if O in e}
links=[]
for tri in T:
    es={edge(a,b) for a,b in combinations(tri,2)}
    if len(es&zero)==1: links.append(tuple(es-zero))
component={min(radial)}
while True:
    old=len(component)
    for i,j in links:
        if i in component or j in component: component.update((i,j))
    if len(component)==old: break
assert component==radial
print("defects: boundary zero",init,"forced zero total",len(zero),
      "remaining equal, nonnegative",len(component))

# Parameterize ALL fine hives: boundary coarse values are 2*h[p].
# If D is the common radial defect and Z=H(2O), set y=(Z+D)/2,
# x=Z-y. On a radial midpoint H(O+b)=h[b]+y, so y and x are integral.
x,y,t=S.symbols("x y t")
h={p:(t if p==O else S.Symbol("h%d%d"%p)) for p in grid(3)}
H={plus(p,p):(x+y if p==O else 2*h[p]) for p in grid(3)}
for a,b in E:
    H[plus(a,b)]=(y+h[b if a==O else a] if O in (a,b) else h[a]+h[b])
assert set(H)==set(grid(6))
R=rhombi(3)
r3=[slack(q,h) for q in R]
L=[S.expand(-r.subs(t,0)) for r in r3 if r.coeff(t)==1]
U=[r.subs(t,0) for r in r3 if r.coeff(t)==-1]
assert len(L)+len(U)==len(R)
got=Counter(slack(q,H) for q in fine)
expected=Counter([S.Integer(0)]*21+[y-x]*6
                 +[z-l for l in L for z in (x,y)]
                 +[u-y for u in U for _ in range(2)])
assert got==expected, (got-expected,expected-got)
print("rank-3 lower bounds",list(map(str,L)))
print("rank-3 upper bounds",list(map(str,U)))
print("45 rank-6 slacks: 21 zero, 6 (y-x),",len(L),
      "each (x-L_i),(y-L_i),",len(U),"each twice (U_j-y)")

# Branch on the attaining bounds. On each branch let ell=L_i, U_j=ell+2.
# After eliminating the shared boundary, the projected feasibility problem
# is EXACT integer enumeration in (X,Y)=(x-ell,y-ell).
# For a fixed boundary, lex order on the variable hive entries is determined
# by the varying parts in this tuple; constant offsets cancel in comparisons.
forms=tuple((S.expand(H[p]).coeff(x),S.expand(H[p]).coeff(y))
            for p in grid(6) if H[p].has(x,y))
def lexkey(pair):
    return tuple(int(a)*pair[0]+int(b)*pair[1] for a,b in forms)
pairs=sorted([(a,b) for a in range(3) for b in range(3) if a<=b],key=lexkey)
assert len(set(map(lexkey,pairs)))==6
def chains(k,previous):
    if k==0: return 1
    return sum(chains(k-1,key) for key in map(lexkey,pairs)
               if previous is None or previous<key)
six,seven=chains(6,None),chains(7,None)
branches={(i,j):(six,seven) for i in range(len(L)) for j in range(len(U))}
assert set(branches.values())=={(1,0)}
print("lex order on normalized pairs",pairs)
print("attaining-rhombus branches",len(branches),
      "seven-hive feasible branches",sum(v[1]>0 for v in branches.values()))
```

