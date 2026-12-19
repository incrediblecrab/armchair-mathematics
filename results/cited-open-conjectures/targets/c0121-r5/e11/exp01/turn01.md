```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="a9_separator_"))
src = r'''
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb, gcd
import numpy as np

def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

edges=list(combinations(range(7),2))
diag=[(a,b) for a,b in edges if b>a+1 and (a,b)!=(0,6)]
seeds=[t for t in combinations(diag,4) if not any(cross(e,f) for e,f in combinations(t,2))]
assert len(seeds)==42

unit=[256**j for j in range(4)]
bias=128*sum(unit)
def coord(e,j): return ((e+bias)//unit[j])%256-128
def unpack(e): return tuple(coord(e,j) for j in range(4))
one={0:1}
def mul(P,Q):
    out=defaultdict(int)
    for a,c in P.items():
        for b,d in Q.items(): out[a+b]+=c*d
    return dict(out)
def add(P,Q):
    out=P.copy()
    for b,d in Q.items(): out[b]=out.get(b,0)+d
    return out

@cache
def chart(t):
    @cache
    def p(i,j):
        if i>j: return p(j,i)
        if (i,j) not in diag: return one
        if (i,j) in t: return {unit[t.index((i,j))]:1}
        a,b=next(e for e in t if cross((i,j),e))
        num=add(mul(p(i,a),p(j,b)),mul(p(i,b),p(j,a)))
        return {k-unit[t.index((a,b))]:v for k,v in num.items()}
    for a,b,c,d in combinations(range(7),4):
        assert mul(p(a,c),p(b,d))==add(mul(p(a,b),p(c,d)),mul(p(a,d),p(b,c)))
    assert max(abs(z) for i,j in edges for e in p(i,j) for z in unpack(e)) < 3
    return {f:p(*f) for f in edges}

def residuals(t,u,E):
    fs=[f for f in diag if f not in t and not f[0]<u<f[1]]
    P=chart(t)
    def visit(prev,prod,i):
        yield prev,prod
        if len(prev)<E:
            for h in range(i,len(fs)):
                f=fs[h]
                if not any(cross(f,g) for g in prev):
                    yield from visit(prev+(f,),mul(prod,P[f]),h)
    return visit((),one,0)

def tables(D,E):
    assert 2*(D+E)<120
    A={}; B={}; nside=0
    blank=(0,)*(D+1)
    for t in seeds:
        P=chart(t)
        dirs=[j for j,(a,b) in enumerate(t) if (a+b)%2]
        for u in range(1,6):
            U,V=P[0,u],P[u,6]
            up=[one]; vp=[one]
            for i in range(D):
                up.append(mul(up[-1],U)); vp.append(mul(vp[-1],V))
            H=[mul(up[k],vp[D-k]) for k in range(D+1)]
            for L,F in residuals(t,u,E):
                nside+=1
                col={}
                for k,h in enumerate(H):
                    for e,v in mul(h,F).items():
                        if e not in col: col[e]=[0]*(D+1)
                        col[e][k]=v
                for e,row in col.items():
                    g=gcd(*row)
                    b=tuple(v//g for v in row)
                    if b not in B: B[b]=(t,u,L,unpack(e),g)
                for j in dirs:
                    lines=defaultdict(dict)
                    for e,row in col.items():
                        q=coord(e,j)
                        lines[e-q*unit[j]][q]=row
                    for e,line in lines.items():
                        lo,hi=min(line),max(line)
                        if hi-lo<2: continue
                        g=gcd(*(gcd(*r) for r in line.values()))
                        a=tuple(tuple(v//g for v in line.get(q,blank)) for q in range(lo,hi+1))
                        if a not in A: A[a]=(t,u,L,j,unpack(e),lo,g)
    return A,B,nside

def regular(b):
    pos=[i for i,v in enumerate(b) if v]
    return (not pos or len(pos)==pos[-1]-pos[0]+1) and all(
        b[i]**2>=b[i-1]*b[i+1] for i in range(1,len(b)-1))

def scan(D,E):
    A,B,nside=tables(D,E)
    profiles=list(B)
    weights=[comb(D,k) for k in range(D+1)]
    wb=[[v*h for v,h in zip(b,weights)] for b in profiles]
    bound=(D+1)*max(map(max,wb))*max(max(map(max,a)) for a in A)
    dtype=np.int64 if 4*bound*bound < 2**63 else object
    W=np.array(wb,dtype=dtype).T
    triples=ties=ngap=nfail=nvalley=0
    ex=None
    for a,am in A.items():
        ar=np.array(a,dtype=dtype)
        G=ar@W
        x,y,z=G[:-2],G[1:-1],G[2:]
        active=(x>0)&(z>0)
        triples+=int(active.sum())
        det=y*y-x*z
        ties+=int(((det==0)&active).sum())
        bad=det<0
        hasgap=(np.maximum.accumulate(G>0,axis=0)&np.maximum.accumulate((G>0)[::-1],axis=0)[::-1]&(G==0)).any(axis=0)
        diff=G[1:]-G[:-1]
        valley=(np.maximum.accumulate(diff<0,axis=0)&(diff>0)).any(axis=0)
        nfail+=int(bad.sum()); ngap+=int(hasgap.sum()); nvalley+=int(valley.sum())
        if bad.any() or valley.any():
            i=int(np.flatnonzero(bad.any(axis=0)|valley)[0])
            print("FAIL",D,am,B[profiles[i]],"A",a,"B",profiles[i],"G",list(G[:,i]),flush=True)
            return
        if ex is None and len(a)>=4 and len(set(am[2]))>=1:
            for i,b in enumerate(profiles):
                if not B[b][2] or sum(v>0 for v in b)<2: continue
                contrib=[[v*w for v,w in zip(r,wb[i])] for r in a]
                for h in range(1,len(a)-1):
                    r,s=contrib[h-1],contrib[h+1]
                    if (sum(v>0 for v in contrib[h])>=2 and max(r)>0 and max(s)>0
                        and not any(v==max(r) and w==max(s) for v,w in zip(r,s))):
                        ex=(am,B[b],contrib,[int(g) for g in G[:,i]])
                        break
                if ex: break
    print("scan",dict(D=D,E=E,reduced_side_cases=nside,A=len(A),B=len(B),
          nonregular_B=sum(not regular(b) for b in B),normalized_pairs=len(A)*len(B),
          positive_flank_triples=triples,equalities=ties,lc_failures=nfail,
          gapped_rows=ngap,descent_then_ascent=nvalley),flush=True)
    print("switching example (left metadata,right metadata,weighted normalized contributions,row)",ex,flush=True)
'''
(work/"glue.py").write_text(src)
print("workspace:",work,flush=True)
exec(compile(src,"glue.py","exec"))
for D in (2,3,4):
    scan(D,2)
```
