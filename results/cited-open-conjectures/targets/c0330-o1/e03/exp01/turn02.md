```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import tempfile, os, shutil, struct

work = tempfile.mkdtemp(prefix="m611_root_", dir=".")
print("work", work, "compilers", [(p,shutil.which(p)) for p in ("g++","clang++","geng","nauty-geng")], flush=True)

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z-=a

def templates(d):
    r=10-d
    for inner in range(1+(r==2)):
        for ns in product(range(d+1),repeat=1<<r):
            if sum(ns)<4: continue
            H=[0]*r
            if inner: H[:2]=[2,1]
            for t,n in enumerate(ns):
                for _ in range(n):
                    for i in bits(t): H[i]|=1<<len(H)
                    H.append(t)
            w=len(H); h=sum(x.bit_count() for x in H)//2
            if max(x.bit_count() for x in H)>d or d*(d+1)//2+r*d//2+h<46: continue
            edges=[(1<<i)|(1<<j) for i in range(w) for j in bits(H[i]) if j>i]
            covers=[]; enc=[]
            for C in combinations(range(w),r):
                z=sum(1<<i for i in C)
                if not all(z&e for e in edges): continue
                covers.append(z)
                if r==2 and not inner and not(H[C[0]]>>C[1]&1) and (H[C[0]]|H[C[1]]).bit_count()<=2: continue
                if r==2 and not(H[C[0]]>>C[1]&1) and (H[C[0]]|H[C[1]]).bit_count()<=2: continue
                for p in ((C,C[::-1]) if r==2 else (C,)):
                    cnt=[0]*(1<<r)
                    for j in range(w):
                        if not z>>j&1:
                            cnt[sum((H[j]>>i&1)<<k for k,i in enumerate(p))]+=1
                    enc.append((int(r==2 and bool(H[p[0]]>>p[1]&1)),tuple(cnt)))
            if enc and (inner,ns)==min(enc):
                yield H,covers,h

@lru_cache(None)
def signatures(opts,lo,hi,r):
    return [(pat,len(pat),tuple(sum(t>>i&1 for t in pat) for i in range(r)))
            for k in range(lo,hi+1) for pat in combinations_with_replacement(opts,k)]

def profiles(d,H,covers,h):
    r=10-d; g=[]; w=len(H)
    for j in [*range(r,w),-1]:
        bit=1<<j if j>=0 else 0
        opts=tuple(t for t in range(1<<r) if any(not((bit|t)&~c) for c in covers))
        g.append((bit,H[j] if j>=0 else -1,opts,int(j>=0 and not H[j]),d-(H[j].bit_count() if j>=0 else 0)))
    cap=tuple(d-H[i].bit_count() for i in range(r))
    def rec(j,left,cap,prev,rows):
        if j==len(g):
            if left or any(x==d for x in cap): return
            q=sum(t.bit_count() for t in rows)
            bmax=d*(d+1)//2+q+h-46
            if 2*bmax>=q:
                yield rows,bmax
            return
        bit,typ,opts,lo,hi=g[j]
        if not bit: lo=left
        same=j+1<len(g) and typ==g[j+1][1]
        for pat,k,used in signatures(opts,lo,min(hi,left),r):
            if pat>=prev and all(u<=c for u,c in zip(used,cap)):
                yield from rec(j+1,left-k,tuple(c-u for c,u in zip(cap,used)),
                               pat if same else (),rows+[bit|t for t in pat])
    yield from rec(0,d,cap,(),[])

# Necessary screen from a W-edge uv: its common s-clique can contain x or
# use A, not both. With A it needs at least t vertices forming a clique
# of B=G[A], each nonadjacent in F to u,v. Charge their forced degrees
# and all other row degrees against the same B-edge budget.
def w_screen(d,H,rows,bmax):
    w=len(H); s=w-(10-d)
    rd=[t.bit_count() for t in rows]
    for u in range(w):
        for v in bits(H[u]):
            if v<=u: continue
            uv=(1<<u)|(1<<v)
            avail=w-(H[u]|H[v]|uv).bit_count()
            if avail+1>=s: continue
            t=s-avail
            allowed=sorted((rd[i] for i in range(d) if not rows[i]&uv),reverse=True)
            if len(allowed)<t or t*(t-1)//2>bmax: return False
            if sum(rd)+sum(max(0,t-1-k) for k in allowed[:t])>2*bmax: return False
    return True

for d in (9,8):
    raw=Counter(); surviving=Counter(); orders=Counter()
    with open(os.path.join(work,f"d{d}.txt"),"x") as f:
        for H,covers,h in templates(d):
            for rows,bmax in profiles(d,H,covers,h):
                raw[bmax]+=1
                if not w_screen(d,H,rows,bmax): continue
                surviving[bmax]+=1; orders[len(H)+1+d]+=1
                print(len(H),bmax,*H,*rows,file=f)
    print("degree",d,"raw profiles by bmax",sorted(raw.items()),"total",sum(raw.values()),
          "after W-edge clique budget",sorted(surviving.items()),"total",sum(surviving.values()),
          "by n",sorted(orders.items()),flush=True)
```
