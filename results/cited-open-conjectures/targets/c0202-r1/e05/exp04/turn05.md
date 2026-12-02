```python
from pathlib import Path
from collections import defaultdict, Counter
import gzip, hashlib, shutil, subprocess, tempfile

# Rebuild the union without relying on files surviving between runs. This
# extremum search skips only intervals on which one explicit rotation wins;
# it uses neither the prefix automaton nor the length-38 sweep.
def gray(r):
    return r ^ (r >> 1)

def rank(x):
    for h in (1, 2, 4, 8, 16, 32):
        x ^= x >> h
    return x

def minimum(x, n):
    m = (1 << n) - 1
    best = rank(x)
    for _ in range(1, n):
        x = ((x << 1) & m) | (x >> (n - 1))
        best = min(best, rank(x))
    return best

def split(a, b):
    h = (a ^ b).bit_length()
    return ((a >> h) * 2 + 1) << (h - 1)

cuts = defaultdict(set)
U = "000011"
for v in range(32):
    if v.bit_count() % 2:
        V = f"{v:05b}"
        for w in range(128):
            h = int(U + V + U + f"{w:07b}" + U + V + U, 2)
            for tag, p in (("W", rank(h)), ("R", h)):
                for edge in (p, p + 1):
                    cuts[53, edge << 12].add(tag)

for k in (17, 19):
    n = 3*k + 2
    m = (1 << k) - 1
    seen = bytearray(1 << k)
    prev = None
    for r in range(1 << k):
        y = gray(r)
        if seen[y]:
            continue
        t = y
        while not seen[t]:
            seen[t] = 1
            t = ((t << 1) & m) | (t >> (k - 1))
        if prev is not None and r > prev + 1:
            x = gray(prev)
            assert (x ^ y).bit_count() == 1
            for s in (1, 2):
                u = minimum((((x << (2*k)) | (x << k) | x) << 2) | s, n)
                v = minimum((((x << (2*k)) | (y << k) | x) << 2) | s, n)
                cuts[n, split(u,v)].add("P")
        prev = r

cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using I=int64_t; using U=uint64_t;
static I mask(int k){return (I(1)<<k)-1;}
static I rot(I r,int n,int j){
    U x=r^(r>>1);
    x=((x<<j)&mask(n))|(x>>(n-j));
    x^=x>>1; x^=x>>2; x^=x>>4; x^=x>>8; x^=x>>16; return x^(x>>32);
}
// Exact maximum of rotated_rank-r on L,L+2,...,R. For fixed parity of
// H,T in r=H*2^(n-j)+T, the difference decreases with H and is monotone
// in T. Split the interval into at most three rectangles in (H,T).
static I upper(I L,I R,int n,int j){
    int l=n-j,c=L&1;
    I m=mask(l),A=L>>l,B=R>>l,best=INT64_MIN;
    auto rect=[&](I a,I b,I d,I e){
        for(int p=0;p<2;p++){
            I h=a+((a^p)&1), t=p?d+((d^c)&1):e-((e^c)&1);
            if(h>b || t<d || t>e)continue;
            I r=(h<<l)|t; best=std::max(best,rot(r,n,j)-r);
        }
    };
    if(A==B)rect(A,B,L&m,R&m);
    else {rect(A,A,L&m,m);rect(A+1,B-1,0,m);rect(B,B,0,R&m);}
    assert(best!=INT64_MIN);
    return best;
}
static int witness(I r,int n){
    int shift=0; I best=r;
    for(int j=1;j<n;j++){I t=rot(r,n,j);if(t<best){best=t;shift=j;}}
    return shift;
}
// Find the longest initial parity interval certified by this shift.
static I length(I r,I limit,int dir,int n,int j){
    I cap=1+(limit-r)/(2*dir),lo=1,hi=1;
    auto ok=[&](I h){
        I t=r+2*dir*(h-1);
        return upper(std::min(r,t),std::max(r,t),n,j)<0;
    };
    while(hi<cap){
        hi=std::min(cap,2*hi);
        if(!ok(hi))break;
        lo=hi;
    }
    while(lo<hi){
        I m=(lo+hi+1)/2;
        if(ok(m))lo=m;else hi=m-1;
    }
    return lo;
}
static I near(I C,int n,int dir,int c){
    I r=dir<0?C-1:C;
    r+=dir*((r^c)&1);
    I limit=dir<0?1:mask(n-1);
    limit-=dir*((limit^c)&1);
    while(dir*(limit-r)>=0){
        int j=witness(r,n);
        if(!j)return r;
        r+=2*dir*length(r,limit,dir,n,j);
    }
    return -1;
}
int main(){
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    int n; I C;
    while(std::cin>>n>>C){
        I a=std::max(near(C,n,-1,0),near(C,n,-1,1));
        I b0=near(C,n,1,0),b1=near(C,n,1,1);
        I b=(b0<0||b1<0)?std::max(b0,b1):std::min(b0,b1);
        assert(a>0 && a<C && C<=b && b<=mask(n-1));
        std::cout<<n<<' '<<C<<' '<<a<<' '<<b;
        for(int side=0;side<2;side++)for(int c=0;c<2;c++){
            I L=side?C:a+1,R=side?b-1:C-1;
            L+=(L^c)&1; R-=(R^c)&1;
            std::cout<<" |";
            while(L<=R){
                int j=witness(L,n);assert(j);
                I h=length(L,R,1,n,j),t=L+2*(h-1);
                I mx=upper(L,t,n,j);assert(mx<0);
                std::cout<<' '<<t<<':'<<j<<':'<<mx;
                L=t+2;
            }
        }
        std::cout<<'\n';
    }
}
'''

# A separate checker maximizes the affine expression directly, without
# rotating Gray words or calling any native search/check routine.
def check_bound(n, j, L, R):
    ell = n - j
    stride = 1 << ell
    hm, tm = (1 << j) - 1, stride - 1
    A, d = divmod(L, stride)
    B, e = divmod(R, stride)
    rects = ([(A, B, d, e)] if A == B else
             [(A, A, d, tm), (A+1, B-1, 0, tm), (B, B, 0, e)])
    c = L & 1
    best = None
    for a,b,lo,hi in rects:
        for p in (0,1):
            H = a + ((p ^ a) & 1)
            Tmin, Tmax = lo + ((lo ^ c) & 1), hi - ((hi ^ c) & 1)
            if H > b or Tmin > Tmax:
                continue
            for T in (Tmin,Tmax):
                v = ((tm-T if p else T) << j) + (hm-H if p^c else H) - H*stride-T
                best = v if best is None else max(best,v)
    return best

with tempfile.TemporaryDirectory(prefix="dd-union-") as tmp:
    tmp = Path(tmp)
    (tmp/"q.cpp").write_text(cpp)
    cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    subprocess.run([cc,"-std=c++17","-O3",str(tmp/"q.cpp"),"-o",str(tmp/"q")],check=True)
    raw = subprocess.check_output([str(tmp/"q")],
              input="".join(f"{n} {C}\n" for n,C in sorted(cuts)).encode(),
              timeout=210)

rows = defaultdict(dict)
segments = Counter()
fail = []
seen = set()
for line in raw.splitlines():
    header,*groups = line.split(b" |")
    n,C,a,b = map(int,header.split())
    assert len(groups) == 4 and (n,C) in cuts and (n,C) not in seen
    seen.add((n,C))
    assert a < C <= b and minimum(gray(a),n)==a and minimum(gray(b),n)==b
    for i,group in enumerate(groups):
        L,R = (a+1,C-1) if i<2 else (C,b-1)
        L += (L^i)&1
        R -= (R^i)&1
        for item in group.split():
            t,j,mx = map(int,item.split(b":"))
            assert L<=t<=R and (t-L)%2==0 and 1<=j<n
            assert mx == check_bound(n,j,L,t) and mx<0
            L=t+2
            segments[n]+=1
        assert L>R
    for tag in cuts[n,C] | {"union"}:
        rows[n,tag][C]=(a,b)
    if (gray(a)^gray(b)).bit_count()!=1:
        fail.append((n,C,a,b))
assert seen==set(cuts)
for (n,tag),table in sorted(rows.items()):
    pairs=set(table.values())
    print(n,tag,"cuts",len(table),"distinct pairs",len(pairs),
          "distinct nonunit",sum(b>a+1 for a,b in pairs),
          "max gap",max(b-a for a,b in pairs))
for f,g in (("W","R"),("W","P"),("R","P")):
    X,Y=rows[53,f],rows[53,g]
    print("53 overlaps",f,g,"cuts",len(X.keys()&Y.keys()),
          "pairs",len(set(X.values())&set(Y.values())))
print("checked signed interval maxima",dict(segments),"displayed failures",len(fail),fail[:3])
with tempfile.NamedTemporaryFile(prefix="dd-checked-union-",suffix=".txt.gz",dir=".",delete=False) as out:
    out.write(gzip.compress(raw,compresslevel=5,mtime=0))
    print("combined independently checked per-cut certificates",out.name,
          "uncompressed SHA256",hashlib.sha256(raw).hexdigest())
```
