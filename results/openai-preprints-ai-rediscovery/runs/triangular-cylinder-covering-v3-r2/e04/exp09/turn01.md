```python
from fractions import Fraction as F
from itertools import combinations

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(s,a): return tuple(s*x for x in a)
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def orient(a,b,c): return cross(sub(b,a),sub(c,a))
def hull(P):
    P=sorted(set(P))
    def half(S):
        H=[]
        for p in S:
            while len(H)>=2 and orient(H[-2],H[-1],p)<=0: H.pop()
            H.append(p)
        return H[:-1]
    return half(P)+half(P[::-1])
def area(P):
    return abs(sum(cross(a,b) for a,b in zip(P,P[1:]+P[:1])))/2
def inside(p,P):
    return all(orient(a,b,p)>=0 for a,b in zip(P,P[1:]+P[:1]))

I=range(4)
v=[tuple(F(i==j) for j in I) for i in I]
g=tuple(F(1,4) for _ in I)
m={(i,j):scale(F(1,2),add(v[i],v[j])) for i,j in combinations(I,2)}
cells={}
for i in I:
    adj=[p for ij,p in m.items() if i in ij]
    opp=[p for ij,p in m.items() if i not in ij]
    cells['K',i]=[v[i]]+adj
    cells['H',i]=[g]+adj
    cells['L',i]=[g]+opp

def pt(x,y): return F(x),F(y)
o=pt(0,0); b=pt(F(1,2),0); c=pt(0,F(1,2)); e=add(b,c); z=scale(F(1,2),e)
edge_atoms=[[o,b,z],[o,z,c],[b,e,z],[z,e,c],[b,pt(1,0),e],[c,e,pt(0,1)]]
mid_atoms=[]
for i in range(4):
    def rot(p):
        for _ in range(i): p=(-p[1],p[0])
        return p
    a=pt(F(1,2),-F(1,2)); d=pt(F(1,2),F(1,2))
    mid_atoms += [[rot(p) for p in T] for T in ([o,a,d],[a,pt(1,0),d])]
for name,proj,atoms in [
    ('edge',lambda p:(p[2],p[3]),edge_atoms),
    ('midpoint',lambda p:(p[0]-p[1],p[2]-p[3]),mid_atoms)]:
    incidence=[[] for _ in atoms]
    for key,S in cells.items():
        P=hull(list(map(proj,S)))
        ids=[j for j,T in enumerate(atoms) if all(inside(p,P) for p in T)]
        assert area(P)==sum(area(atoms[j]) for j in ids)
        for j in ids: incidence[j].append(''.join(map(str,key)))
    print(name,'atoms (area, shadow memberships):',
          [(str(area(T)),','.join(M)) for T,M in zip(atoms,incidence)])

# Exact Fubini in coordinates (x,y,w)=(lambda_2,lambda_3,lambda_0).
# Halfspaces use coefficient order (constant,x,y,w) and sense >=0.
one=(F(1),F(0),F(0),F(0))
lam=[(0,0,0,1),(1,-1,-1,-1),(0,1,0,0),(0,0,1,0)]
lam=[tuple(map(F,a)) for a in lam]
h=scale(F(1,2),one); q=scale(F(1,4),one)
O=lam+[sub(h,a) for a in lam]
tests={'parent':[lam],'octahedron':[O],
       'slabs':[lam+[sub(q,a)] for a in lam],
       'K':[lam+[sub(a,h)] for a in lam],
       'H':[O+[sub(a,b) for b in lam]+[sub(add(a,b),h) for b in lam] for a in lam],
       'L':[O+[sub(b,a) for b in lam]+[sub(h,add(a,b)) for b in lam] for a in lam]}
def val(f,p): return f[0]+f[1]*p[0]+f[2]*p[1]
def clip(P,f):
    R=[]
    for a,b in zip(P,P[1:]+P[:1]):
        A,B=val(f,a),val(f,b)
        if A>=0: R.append(a)
        if A*B<0: R.append(add(a,scale(A/(A-B),sub(b,a))))
    return R
def capture(T,planes):
    lo=set(); hi=set(); P=T
    for f in planes:
        if f[3]==0: P=clip(P,f[:3])
        else: (lo if f[3]>0 else hi).add(scale(-1/f[3],f[:3]))
    ans=F(0)
    for l in lo:
        for u in hi:
            length=sub(u,l)
            R=clip(P,length)
            for k in lo-{l}: R=clip(R,sub(l,k))
            for k in hi-{u}: R=clip(R,sub(k,u))
            for a,b in zip(R[1:-1],R[2:]):
                ans+=abs(orient(R[0],a,b))*(val(length,R[0])+val(length,a)+val(length,b))/6
    return ans
full=[o,pt(1,0),pt(0,1)]
vols={k:sum(capture(full,S) for S in orbit) for k,orbit in tests.items()}
print('orbit volumes / simplex volume:',{k:str(6*u) for k,u in vols.items()})
# A single area budget t^2 |atom| on each of the two long-chord atoms
# of each edge, zero on every other atom (including all midpoint axes).
# For each test separately, take the best triangle homothetic about a
# vertex of that atom. This gives LOWER bounds on the exact capture caps.
for t in [F(4,7),F(5,9),F(8,15)]:
    def testcap(S):
        return sum(max(capture([add(p,scale(t,sub(a,p))) for a in T],S)
                       for p in T) for T in edge_atoms[:2])
    ratios={k:6*sum(testcap(S) for S in orbit)/vols[k] for k,orbit in tests.items()}
    print('cost / half budget =',3*t*t,'capture lower bounds / demand:',
          {k:str(r) for k,r in ratios.items()})
```
