```python
from pathlib import Path
import gzip, hashlib, json
from collections import Counter

def gray(r):
    return r ^ (r >> 1)

def rank(x):
    for h in (1, 2, 4, 8, 16, 32):
        x ^= x >> h
    return x

def rotated(r, n, j):
    x = gray(r)
    return rank(((x << j) & ((1 << n) - 1)) | (x >> (n - j)))

def max_delta(n, j, c, L, R):
    # Exact maximum of rk(rho^j(g(r)))-r over L<=r<=R, r%2=c.
    # Write r=H*2^l+T. For fixed b=H%2 and c, the rotated rank is
    # (T or complement(T))*2^j + (H or complement(H)); the complement
    # flags are b and b^c respectively. Thus delta decreases with H,
    # and increases with T precisely when b=0.
    l = n-j
    m = (1 << l)-1
    h0,h1 = L >> l,R >> l
    rects = ([(h0,h1,L&m,R&m)] if h0==h1 else
             [(h0,h0,L&m,m),(h0+1,h1-1,0,m),(h1,h1,0,R&m)])
    best = None
    for A,B,D,E in rects:
        for b in (0,1):
            H = A+((A^b)&1)
            T = D+((D^c)&1) if b else E-((E^c)&1)
            if H>B or not D<=T<=E:
                continue
            r = (H << l) | T
            delta = rotated(r,n,j)-r
            best = delta if best is None else max(best,delta)
    return best

for n in range(2,7):
    for j in range(1,n):
        ds = [rotated(r,n,j)-r for r in range(1<<n)]
        for L in range(1<<n):
            for R in range(L,1<<n):
                for c in (0,1):
                    assert max_delta(n,j,c,L,R)==max(ds[L+((L^c)&1):R+1:2],default=None)
print("All interval-maximum formulas checked exhaustively at n=2..6.",flush=True)

def short_certificate(n,C,a,b):
    assert a<C<=b
    assert min(rotated(a,n,j) for j in range(n))==a
    assert min(rotated(b,n,j) for j in range(n))==b
    print("case n,C,a,b:",n,C,a,b,"a XOR b:",a^b,
          "displayed distance:",(gray(a)^gray(b)).bit_count(),
          "dyadic split:", ((a >> (a^b).bit_length())*2+1) << ((a^b).bit_length()-1))
    for c in (0,1):
        L = a+1+(((a+1)^c)&1)
        R = b-1-(((b-1)^c)&1)
        parts=[]
        while L<=R and len(parts)<100:
            best=None
            for j in range(1,n):
                if rotated(L,n,j)>=L:
                    continue
                lo,hi=0,(R-L)//2
                while lo<hi:
                    mid=(lo+hi+1)//2
                    if max_delta(n,j,c,L,L+2*mid)<0:
                        lo=mid
                    else:
                        hi=mid-1
                end=L+2*lo
                if best is None or end>best[0]:
                    best=(end,j)
                if end==R:
                    break
            assert best is not None
            end,j=best
            bound=max_delta(n,j,c,L,end)
            assert bound<0
            parts.append((L,end,j,bound))
            L=end+2
        print("parity",c,"fully covered",L>R,"segments",len(parts),
              "(inclusive first,last,left shift,max rank difference):",
              parts if len(parts)<=12 else parts[:2]+parts[-2:],flush=True)

short_certificate(53,413213459468288,413213410209598,413213459468481)
short_certificate(59,123526008212029440,123525978761127058,123526037662931821)
a,b=(1<<20)-2,(1<<20)+2
short_certificate(38,1<<20,a,b)
print("n=38 small exempt control:",f"{gray(a):038b}",f"{gray(b):038b}",
      "interior ranks after shift 19:",[rotated(r,38,19) for r in range(a+1,b)])

old=Path("dd53-cuts-1y9o0ajg.json.gz")
native=Path("dd-extrema-jeao5uu_")
plant=native/"planted-53.tsv.gz"
if old.is_file() and plant.is_file():
    data=gzip.decompress(old.read_bytes())
    assert hashlib.sha256(data).hexdigest()=="fce5b58532a58b7262f9c4faff6799f248b757ce7c1c43df5b0dc5d349cd17b1"
    rows=json.loads(data)["rows"]
    oldcuts={C:(a,b) for C,a,b in rows}
    data=gzip.decompress(plant.read_bytes())
    assert hashlib.sha256(data).hexdigest()=="2b77a714975baebb0cea46aa19ac0e77f68d9680f5114df90518c761f0ce20c8"
    newcuts={}
    for line in data.splitlines():
        C,a,b=map(int,line.split(b"\t",3)[:3])
        newcuts[C]=(a,b)
    for C in oldcuts.keys() & newcuts.keys():
        assert oldcuts[C]==newcuts[C]
    A,B=set(oldcuts.values()),set(newcuts.values())
    print("n=53 union: original-family cuts, planted cuts, unique cuts, old pairs, planted pairs, pair overlap, unique pairs:",
          len(oldcuts),len(newcuts),len(oldcuts.keys()|newcuts.keys()),len(A),len(B),len(A&B),len(A|B))
```
