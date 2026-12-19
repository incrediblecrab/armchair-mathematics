```python
from math import comb
from functools import cache
from itertools import product
from pysat.formula import IDPool
from pysat.solvers import Solver
from time import monotonic

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[i-t] for t in range(k) if 0<=i-t<len(p)) for i in range(len(p)+k-1)]
    return tuple(p)

def at(h,i): return h[i] if 0<=i<len(h) else 0

@cache
def growth(x,i):
    if i==0: return 5 if x else 0
    n=x; z=0
    for j in range(i,0,-1):
        if not n: break
        t=j
        while comb(t+1,j)<=n: t+=1
        z+=comb(t+1,j+1); n-=comb(t,j)
    return z-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    if not (0<=x<=at(P,i) and 0<=y<=at(P,i+1)): return False
    return i>=len(P)-1 or (y<=growth(x,i) and P[i]-x<=growth(P[i+1]-y,len(P)-2-i))

def fits(h,P):
    return all(step(P,i,at(h,i),at(h,i+1)) for i in range(max(len(h),len(P))))
def ok(h):
    if h[0]!=1 or min(h)<0: return False
    v=at(h,1); z=at(h,2)
    if v>5 or z>comb(v+1,2): return False
    q=next(q for q in range(v+1) if z>=comb(v-q+1,2))
    return fits(h,ci(v,q))

U,V,M=ci(5),ci(4),ci(5,1)
a=(1,5,15,25,30,26,16,7)
def ref(h): return tuple(x-at(h,10-i) for i,x in enumerate(U))
def minus(h,g): return tuple(x-y for x,y in zip(h,g))

# A genuine numerical *flag*, not just a terminal row. Spread the
# shadow gain across generators so no single increment has >5 linears.
def build(mid,incs):
    g=(1,5,15,mid,mid,15,5,1); H=[g]
    old=g
    for c,b,f in incs+[(0,0,0)]*(6-len(incs)):
        z=(1,c,b,f,0,0,0,0)
        if not ok(z) or any(x>y for x,y in zip(z,old)): return
        link=minus(g,z[::-1])
        if not ok(link) or not fits(link,U): return
        h=tuple(x+y for x,y in zip(H[-1],z[::-1]))
        if not ok(h) or not fits(h,U) or any(x>y for x,y in zip(h,a)): return
        H.append(h); old=z
    return H

# Fix the position at which one product enters the flag (-1: no
# product anywhere). If F already contains it, its section is exactly
# the four-cubic CI. Otherwise its section is V modulo a nonzero cubic.
def joint(H,entry):
    B=[U]+[ref(h) for h in H]+[ref(a)]
    P=[M if entry>=0 and j>=entry else U for j in range(9)]
    pool=IDPool(); X={}; dom={}; cl=[]
    def forbid(*keys): cl.append([-X[k] for k in set(keys)])
    for j,b in enumerate(B):
        s=int(P[j]==M)
        for i in range(11):
            if i<4: vals=([1,4,10,b[3]-15+s][i],)
            else: vals=tuple(range(max(0,b[i]-min(b[i-1],at(P[j],i-1))),min(b[i],at(V,i))+1))
            if i>=4 and j==0 and s: vals=(at(V,i),)
            if not vals or not all(0<=v<=at(V,i) for v in vals): return
            dom[j,i]=vals
            us=[X.setdefault((j,i,x),pool.id((j,i,x))) for x in vals]
            cl.append(us)
            for k,t in enumerate(us):
                for u in us[:k]: cl.append([-u,-t])
        for i in range(1,10):
            for x in dom[j,i]:
                for y in dom[j,i+1]:
                    if not step(V,i,x,y) or not step(P[j],i-1,b[i]-x,b[i+1]-y):
                        forbid((j,i,x),(j,i+1,y))
        if j==0:
            for i in range(1,6):
                k=11-i
                for x in dom[j,i]:
                    for y in dom[j,k]:
                        if b[i]-x!=b[k]-y: forbid((j,i,x),(j,k,y))
        else:
            for i in range(11):
                for x in dom[j-1,i]:
                    for y in dom[j,i]:
                        if not 0<=x-y<=B[j-1][i]-b[i]:
                            forbid((j-1,i,x),(j,i,y))

    with Solver(name="g4",bootstrap_with=cl) as S:
        for iteration in range(250):
            if not S.solve(): return
            sol=set(S.get_model())
            C=[tuple(next(x for x in dom[j,i] if X[j,i,x] in sol) for i in range(11)) for j in range(9)]
            D=[tuple(b[i+1]-c[i+1] for i in range(10)) for b,c in zip(B,C)]
            # Every new cubic in a section has zero or cyclic image.
            # Enforce its own four-variable CI bound and reflected growth;
            # for the first cubic modulo the four-cubic CI also use symmetry.
            invalid=False
            for j in range(8):
                prev=tuple(at(V,i) for i in range(11)) if j==0 else C[j-1]
                row=minus(prev,C[j])[3:]
                first=(j==0 or (j==1 and entry==0))
                valid=(not any(row) or
                       (ok(row) and fits(row,V) and
                        (not first or row[:6]==row[:6][::-1] and not any(row[6:]))))
                if not valid:
                    ids=[X[k,i,C[k][i]] for i in range(3,9)
                         for k in ((j-1,j) if j else (0,))]
                    S.add_clause([-v for v in ids]); invalid=True
            if not invalid:
                assert all(all(b[i]==c[i]+at(d,i-1) for i in range(11))
                           for b,c,d in zip(B,C,D))
                return C,D

start=monotonic(); ans=None; tested=0
for mid in (15,18,20):
    for c1,c2,c3 in [(4,2,0),(4,3,0),(4,3,1),(4,3,2),(4,4,2),(5,4,2)]:
        for b1,b2,b3 in [(2,0,0),(4,2,0),(6,2,0),(6,3,1),(6,4,1)]:
            if c3==0 and b3: continue
            H=build(mid,[(c1,b1,min(2,b1)),(c2,b2,min(1,b2)),(c3,b3,0)])
            if not H: continue
            for entry in (7,-1,0,3):
                tested+=1
                w=joint(H,entry)
                if w:
                    ans=H,entry,w; break
            if ans or monotonic()-start>190: break
        if ans or monotonic()-start>190: break
    if ans or monotonic()-start>190: break
print("Displayed cap: alternatives tested",tested,"joint witness found",bool(ans),flush=True)
if ans:
    H,entry,(C,D)=ans
    print("All seven level rows:",H)
    print("Product entry index:",entry)
    for j,(c,d) in enumerate(zip(C,D)): print(j,"section",c,"colon",d)

# Exact rebuildable description of the exceptional cap set for the
# trigger <=7 itself, independently of any undocumented historical list.
E=[]
for x,y in product(range(31),range(46)):
    h=(1,5,15,x,y,90-x-y,7,7)
    if sum(h)==125 and fits(h,U) and min(h[3:6])>=15: E.append(h)
print("Exceptional low-only shape count:",len(E))
print("Ranges (a3,min a4,max a4,number of a4):",
      [(x,min(h[4] for h in E if h[3]==x),max(h[4] for h in E if h[3]==x),
        sum(h[3]==x for h in E)) for x in sorted({h[3] for h in E})])
print("Exceptional (b3,b4):",sorted({ref(h)[3:5] for h in E}))
omega=sorted((e for e in product(range(4),repeat=6) if sum(e)==3 and 3 not in e[1:5]),reverse=True)
print("Paper target",omega[7],sum(x*3**(4-i) for i,x in enumerate(omega[7][:5])))
```
