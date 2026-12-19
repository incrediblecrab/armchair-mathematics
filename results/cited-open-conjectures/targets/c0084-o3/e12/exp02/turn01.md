```python
from pathlib import Path
import tempfile

src = r'''
from functools import cache
from collections import Counter

E = (1, 1, 1)
def word(s): return bytes(map(int, s))
def text(r): return ''.join(map(str, r))

# Columns of the Cartan matrix. v represents the simple-coroot pairings
# of w^{-1}rho. Its stabilizer is trivial, and v[i]<0 tests a right descent.
def cart(m):
    a,b,c = m
    pairs = {2:(0,0), 3:(-1,-1), 6:(-1,-3), 0:(-2,-2)}
    p,q = pairs[a]
    r,s = pairs[b]
    t,u = (-3,-1) if a==6 else pairs[c]
    return ((2,q,s),(p,2,u),(r,t,2))
def step(C,v,i):
    a,b,c=C[i]; x,y,z=v; k=v[i]
    return (x-a*k,y-b*k,z-c*k)
def product(C,r):
    v=E
    for i in r: v=step(C,v,i)
    return v
def reduced(C,r):
    v=E
    for i in r:
        if v[i]<0: return False
        v=step(C,v,i)
    return True
def le(C,x,r):
    for i in reversed(r):
        if x[i]<0:
            x=step(C,x,i)
            if x==E: return True
    return x==E

A=cart((2,3,6))
def lifts(C,r):
    @cache
    def rec(v):
        if v==E: return {E:b''}
        out={}
        for i,k in enumerate(v):
            if k<0:
                for p,R in rec(step(A,v,i)).items():
                    assert p[i]>0
                    out.setdefault(step(C,p,i),R+bytes([i]))
        return out
    result=rec(product(A,r))
    rec.cache_clear()
    return result

def interval(C,H,X):
    assert reduced(C,H) and reduced(C,X)
    lo=[product(C,X)]
    for i in reversed(H):
        v=lo[-1]; lo.append(step(C,v,i) if v[i]<0 else v)
    lo.reverse()
    if lo[0]!=E: return {}
    D={E:b''}
    for j,i in enumerate(H):
        B={}; s=bytes([i])
        for v,r in D.items():
            if lo[j]==lo[j+1] or le(C,lo[j+1],r):
                B[v]=r
            if v[i]>0:
                B.setdefault(step(C,v,i),r+s)
        D=B
    return D

def drops(C,r,v):
    # Deleting position j moves the final orbit vector by its prefix
    # pairing times the suffix transform of column j's simple generator.
    p=E; ks=[]
    for i in r:
        ks.append(p[i]); p=step(C,p,i)
    assert p==v
    B=list(C); out=[]
    for i,k in zip(reversed(r),reversed(ks)):
        a,b,c=B[i]
        out.append((v[0]+k*a,v[1]+k*b,v[2]+k*c))
        for j in range(3):
            f=C[j][i]
            if f:
                x,y,z=B[j]
                B[j]=(x-f*a,y-f*b,z-f*c)
    return out

def graph(C,D):
    R=sorted(D.values(),key=lambda r:(len(r),r))
    V=[product(C,r) for r in R]; idx={v:j for j,v in enumerate(V)}
    down=[]; up=[[] for _ in R]; cov=[]
    for j,(v,r) in enumerate(zip(V,R)):
        ds=drops(C,r,v)
        assert len(set(ds))==len(r)
        if j<10:
            assert ds==[product(C,r[:k]+r[k+1:]) for k in reversed(range(len(r)))]
        d=[idx[u] for u in ds if u in idx]
        assert all(k<j for k in d)
        down.append(d); cov.append([k for k in d if len(R[k])+1==len(r)])
        for k in d: up[k].append(j)
    return R,down,up,cov

h=word('1212012120121201212012121')
x=word('201201201201201212')
Hlong=word('01212'*9+'1')
Xlong=word('212'+'012'*11)
triangles=[(2,6,6),(2,0,6),(6,3,6)]
'''
f = tempfile.NamedTemporaryFile(mode='w', prefix='g2lookup_', suffix='.py',
                                dir='.', delete=False)
with f:
    f.write(src)
print("Reusable module:", Path(f.name).name, flush=True)
exec(src)

for m in triangles:
    C=cart(m); Hs=lifts(C,h); Xs=lifts(C,x)
    print("short lift inventory",m,"H",len(Hs),"X",len(Xs),
          "comparable (H,X)",sum(le(C,v,r) for r in Hs.values() for v in Xs),
          flush=True)

for m,H,X in [((2,3,6),h,x)]+[(m,h,x) for m in triangles]+[
        ((2,3,6),Hlong,Xlong),((6,3,6),Hlong,Xlong)]:
    C=cart(m); D=interval(C,H,X)
    print("unchanged",m,len(H),len(X),"[X,H] size",len(D),flush=True)
    if not D: continue
    R,down,up,cov=graph(C,D)
    deg=[len(r)+len(u) for r,u in zip(R,up)]
    assert min(deg)>=len(H) and deg[-1]==len(H)
    profile=Counter((len(R[k])-len(X),deg[k]) for k in up[0])
    detectors=[text(R[k]) for k in up[0] if deg[k]>len(H)]
    print("base degree",deg[0],"up (rise,degree):",sorted(profile.items()),
          "positive anywhere",sum(d>len(H) for d in deg),
          "positive neighbor words",detectors[:16],flush=True)
```
