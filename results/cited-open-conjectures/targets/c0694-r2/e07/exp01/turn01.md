```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="overlap_a6_"))
print("WORK", work, flush=True)
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
import pickle
from pathlib import Path

W = Path(__file__).parent
N = 16
I = bytes(range(N))
swaps = tuple(combinations(range(N), 2))
types4 = ((5,), (4,2), (3,3), (3,2,2), (2,2,2,2))
def mul(a,b):
    return bytes(b[i] for i in a)
def inv(a):
    s = bytearray(len(a))
    for j,k in enumerate(a): s[k]=j
    return bytes(s)
def swap(a,ij):
    i,j=ij
    b=bytearray(a); b[i],b[j]=b[j],b[i]
    return bytes(b)
@lru_cache(80000)
def typ(a):
    seen=set(); ls=[]
    for i in range(len(a)):
        if i not in seen and a[i]!=i:
            j=i; k=0
            while j not in seen:
                seen.add(j); j=a[j]; k+=1
            ls.append(k)
    return tuple(sorted(ls,reverse=True))
def rep(t):
    x=bytearray(I); j=0
    for k in t:
        x[j:j+k]=list(range(j+1,j+k))+[j]
        j+=k
    return bytes(x)
def lengths(a):
    l=[0]*len(a)
    for i in range(len(a)):
        if not l[i]:
            C=[i]; j=a[i]
            while j!=i: C.append(j); j=a[j]
            for j in C: l[j]=len(C)
    return l
@lru_cache(100000)
def key(a,b):
    # Connected components of the two-colored directed permutation graph.
    n=len(a); left={i for i in range(n) if a[i]!=i or b[i]!=i}
    la,lb=lengths(a),lengths(b); parts=[]
    while left:
        u=next(iter(left)); C=[u]; left.remove(u)
        for j in C:
            for v in (a[j],b[j]):
                if v in left: left.remove(v); C.append(v)
        m=min((la[j],lb[j]) for j in C); best=None
        for j in C:
            if (la[j],lb[j])!=m: continue
            lab=[-1]*n; lab[j]=0; order=[j]; code=bytearray()
            for u in order:
                for v in (a[u],b[u]):
                    if lab[v]<0: lab[v]=len(order); order.append(v)
                    code.append(lab[v])
            if best is None or code<best: best=code
        parts.append(bytes(best))
    return tuple(sorted(parts))
@lru_cache(None)
def fold(k):
    # Reconstruct a representative and identify all six root/order choices.
    a=bytearray(I); b=bytearray(I); d=0
    for c in k:
        for i in range(len(c)//2):
            a[d+i]=d+c[2*i]; b[d+i]=d+c[2*i+1]
        d+=len(c)//2
    P=[I,bytes(a),bytes(b)]
    variants=[]
    for r in range(3):
        v=inv(P[r])
        x=mul(P[(r+1)%3],v); y=mul(P[(r+2)%3],v)
        variants.extend((key(x,y),key(y,x)))
    return min(variants)
def build():
    out=[]; nr=[]
    for t in ((),)+types4:
        y=rep(t); yi=inv(y)
        layer=[I]
        for d in (1,2,3):
            nxt={}
            for g in layer:
                for ij in swaps:
                    h=swap(g,ij)
                    if sum(k-1 for k in typ(h))==d:
                        k=key(y,h)
                        if k not in nxt: nxt[k]=h
            layer=list(nxt.values())
        nr.append(len(layer))
        for g in layer:
            row=Counter()
            for ij in swaps:
                z=swap(g,ij); zt=typ(z)
                if zt not in types4: continue
                if not t: var=('p',zt)
                elif y==z: var=('p',t)
                elif typ(mul(z,yi)) in ((3,),(2,2)): continue
                else: var=('t',fold(key(y,z)))
                row[var]+=1
            row[('p',t)]-=1
            out.append({v:c for v,c in row.items() if c})
        print("center",t,"target orbits",nr[-1],flush=True)
    red=list({tuple(sorted(r.items())):r for r in out if r}.values())
    vs=sorted(set().union(*(r.keys() for r in red)))
    print("raw",len(out),"nontrivial",sum(bool(r) for r in out),
          "distinct nontrivial",len(red),"coordinates including constant",len(vs),
          "p/t",Counter(v[0] for v in vs),flush=True)
    with (W/'coverage.pkl').open('wb') as f: pickle.dump((red,vs),f)
if __name__=='__main__': build()
'''
(work / "moments.py").write_text(src)
exec(compile(src, str(work / "moments.py"), "exec"),
     {"__file__": str(work / "moments.py"), "__name__": "__main__"})
```
