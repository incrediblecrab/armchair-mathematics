```python
from pathlib import Path
import tempfile, sys
work = Path("/tmp/square57-mask-lpv8umym")
if not (work / "pool.npy").is_file():
    work = Path(tempfile.mkdtemp(prefix="square57-rank-"))

source = r'''
from itertools import combinations
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import numpy as np
from sympy import factorint

P = (11,13,17,19,23,29,31)
def bits(xs): return sum(1 << x for x in xs)
def pack(b): return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def pool():
    f = Path(__file__).with_name("pool.npy")
    if f.exists():
        M = np.load(f,allow_pickle=False)
    else:
        B = [i for i in range(57) if isqrt(1+24*i)**2==1+24*i]
        U = sorted(set(range(57))-set(B))
        def arr(X,k): return np.array([bits(c) for c in combinations(X,k)],dtype=np.uint64)
        M = np.concatenate([(arr(B,k)[:,None]|arr(U,13-k)).ravel() for k in (10,11,12)])
        for d in range(1,19):
            M=M[(M&(M>>d)&(M>>(2*d))&(M>>(3*d)))==0]
        def pc(x):
            x=x-((x>>1)&np.uint64(0x5555555555555555))
            x=(x&np.uint64(0x3333333333333333))+((x>>2)&np.uint64(0x3333333333333333))
            return (((x+(x>>4))&np.uint64(0x0f0f0f0f0f0f0f0f))*np.uint64(0x0101010101010101))>>56
        for k in range(12,4,-1):
            L=((3*k-(2 if k%2 else 1))**2-1)//24
            for d in range(1,56//(k-1)+1):
                for s in range(57-(k-1)*d):
                    if s>=d and s+(L-1)*d>56: continue
                    w=np.uint64(bits(range(s,min(57,s+L*d),d)))
                    M=M[pc(M&w)<k]
        old=[(0,1,2,31,53,55),(0,1,11,12,23,24),(0,2,24,26,53,55),
             (0,3,22,25,51,54),(0,1,3,13,53,54),(0,1,23,41,52,54),
             (0,1,2,12,53,55),(0,1,11,30,41,52)]
        for S in old:
            for T in (S,tuple(S[-1]-x for x in S)):
                for d in range(1,56//S[-1]+1):
                    for s in range(57-d*S[-1]):
                        w=np.uint64(bits(s+d*x for x in T))
                        M=M[(M&w)!=w]
        M.sort()
        np.save(f,M,allow_pickle=False)
    assert len(M)==64509
    return M

def prep(M):
    allowed, fail={}, {}
    for p in (7,)+P:
        sq={i*i%p for i in range(p)}
        g=next(i for i in range(1,p) if i not in sq)
        allowed[p]=sorted({bits(i for i in range(57) if c*(i+t)%p in sq)
                           for c in (1,g) for t in range(p)})
        fits=np.zeros(len(M),dtype=bool)
        for w in allowed[p]:
            fits |= ((M&np.uint64(((1<<57)-1)^w))==0)
        fail[p]=pack(~fits)
    at=[pack((M&np.uint64(1<<i))!=0) for i in range(57)]
    return allowed,fail,at

def symmetric(allowed,fail,at):
    out=[]
    for h in range(1,112):
        pairs=[(i,h-i) for i in range(57) if i<h-i<57]
        for triple in combinations(pairs,3):
            S=tuple(sorted(x for pair in triple for x in pair))
            c=at[S[0]]
            for x in S[1:]: c &= at[x]
            if not c: continue
            w=bits(S)
            good=[p for p in (7,)+P if len({x%p for x in S})==6]
            sb=tuple(p for p in good if not any(w&~a==0 for a in allowed[p]))
            ep=tuple(p for p in P if p in good and p not in sb)
            covered=0
            for p in ep: covered |= fail[p]
            n=(c&covered).bit_count()
            if n: out.append((n,S,ep,sb,c.bit_count()))
    return sorted(out,key=lambda r:(-r[0],r[1]))

def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D:
            D[k]=x
            return True
        x ^= D[k]
    return False

def normalized(roots):
    e,f,g=sorted(roots)
    s=prod(int(p)**(int(k)//2) for p,k in factorint(gcd(f-e,g-e)).items())
    return ((f-e)//s**2,(g-e)//s**2)

def models(S):
    h=S[0]+S[-1]
    A=[(h-2*i)**2 for i in S[:3]]
    K=-prod(A)
    return normalized(A),normalized([K//a for a in A])

@lru_cache(None)
def descent(B,H):
    # Split elliptic 2-descent, using (X, X-B) on y²=X(X-B)(X-H).
    E=(0,B,H)
    primes=sorted(set([2]+[int(p) for d in (B,H,H-B) for p in factorint(d)]))
    G=[-1]+primes
    n=len(G)
    globalrows={0:1}  # Real place: X cannot be negative.
    cert=[]
    for p in primes:
        width=3 if p==2 else 2
        @lru_cache(None)
        def sc(a):
            assert a
            j=0
            while a%p==0:
                a//=p
                j^=1
            if p==2: return j|{1:0,3:6,5:4,7:2}[a%8]
            return j|(2*int(pow(a%p,(p-1)//2,p)!=1))
        local={}
        witnesses=[]
        target=3 if p==2 else 2
        def add(vals,w):
            k=sc(vals[0])|(sc(vals[1])<<width)
            if insert(local,k): witnesses.append((w,k))
        for i,e in enumerate(E):
            ds=[e-r for r in E]
            ds[i]=prod(t for t in ds if t)
            add(ds,("T",i))
        def test(a,b):
            ds=[a-r*b for r in E]  # b is a square
            if all(ds) and sc(ds[0])^sc(ds[1])^sc(ds[2])==0:
                add(ds,(a,b))
        if p==2:
            for a in range(1,32,2):
                if len(local)==target: break
                test(a,4)
        scale=1
        for j in range(100):
            if len(local)==target: break
            for e in E:
                for t in range(1,17 if p==2 else p+1):
                    if t%p: test(e+scale*t,1)
                    if len(local)==target: break
                if len(local)==target: break
            scale*=p
            if scale>max(H,1)*p**5 and len(local)<target:
                raise ArithmeticError(("local image incomplete",B,H,p,witnesses))
        assert len(local)==target
        normals={}
        for w in range(1,1<<(2*width)):
            if all((w&k).bit_count()%2==0 for k in local.values()):
                insert(normals,w)
        cols=[sc(a) for a in G]+[sc(a)<<width for a in G]
        for w in normals.values():
            insert(globalrows,bits(i for i,v in enumerate(cols) if (w&v).bit_count()%2))
        cert.append((p,witnesses,len(globalrows)))
    return 2*n-len(globalrows)-2,2*n,cert
'''
mod = work / "rank57v2.py"
with mod.open("x") as f:
    f.write(source)
sys.path.insert(0,str(work))
from rank57v2 import *
M=pool()
allowed,fail,at=prep(M)
ranked=symmetric(allowed,fail,at)
assert len(ranked)==1249 and ranked[0][0]==7857
print("workspace:",work,flush=True)
from collections import Counter
import json
stats=Counter()
found=[]
for n,S,ep,sb,count in ranked:
    E1,E2=models(S)
    r1=descent(*E1)[0]
    r2=descent(*E2)[0]
    stats[r1,r2]+=1
    if n>=1200 or not sb:
        print("top or no self-obstruction:",S,n,"rank bounds",r1,r2,flush=True)
    if r1==0 and r2<=1:
        found.append((n,S,ep,sb,count,E1,E2,r2))
print("rank-bound pairs:",sorted(stats.items()))
print("qualifying placements:",len(found),"highest scores:",found[:15])
print("qualifying with no self-obstruction:",[a for a in found if not a[3]][:15])
with (work/"symmetric-results.json").open("x") as f:
    json.dump(found,f)
```
