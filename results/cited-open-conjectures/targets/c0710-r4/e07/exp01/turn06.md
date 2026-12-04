```python
from itertools import combinations
from math import gcd, isqrt
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, shutil, struct, subprocess

bits = int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
quads = []
j = 0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d) != 1: continue
        A,B = b*(d-c),c*(d-b)
        u = (d-b-c)**2
        if u:
            num = (u*u-16*A*B)**2
            den = 16*u*(u+4*A)*(u+4*B)
            if num and 4*num != u*den: continue
        if bits>>j&1:
            for g in range(1,56//d+1):
                for h in range(57-g*d):
                    quads.append((h,h+g*b,h+g*c,h+g*d))
        j += 1
assert j == 499 and len(quads) == 8977

classes = [(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),
           (0,1,8,10,16),(0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),
           (0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)]
def indexmask(S):
    return sum(1<<i for i in S)
def reflection(S):
    return tuple(S[-1]-v for v in reversed(S))
def canonical(S):
    g = gcd(*S)
    T = tuple(v//g for v in S)
    return min(T,reflection(T))

src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
using namespace std;
using U=uint64_t;
U forb[57][57][57], interval[57][57];
const int ord[]={0,12,1,11,2,10,3,9,4,8,5,7,6};
const int gap[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
int pos[13],D;
ofstream out;
void visit(int k,U mask,U banned){
    if(k==13){out.write(reinterpret_cast<const char*>(&mask),8);return;}
    int j=ord[k],lo=(j==12?D:0),hi=(j==0?0:D);
    for(int i=0;i<k;++i){
        int l=ord[i];
        if(l<j) lo=max(lo,pos[i]+gap[j-l+1]);
        else hi=min(hi,pos[i]-gap[l-j+1]);
    }
    if(lo>hi)return;
    for(U choices=interval[lo][hi]&~banned;choices;choices&=choices-1){
        int z=__builtin_ctzll(choices);
        U nb=banned;
        if(k<12)for(int i=1;i<k;++i)for(int l=0;l<i;++l)
            nb|=forb[z][pos[i]][pos[l]];
        pos[k]=z;visit(k+1,mask|(U(1)<<z),nb);
    }
}
bool square(int64_t v){
    if(v<0)return false;
    static const U residues=0x202021202030213ULL;
    if(!((residues>>(v&63))&1))return false;
    int64_t r=sqrt((double)v);
    return r*r==v || (r+1)*(r+1)==v;
}
int main(int argc,char**argv){
    if(argc==3){
        array<int,4> v;
        while(cin>>v[0]>>v[1]>>v[2]>>v[3]){
            do{forb[v[0]][v[1]][v[2]]|=U(1)<<v[3];}
            while(next_permutation(v.begin(),v.end()));
        }
        for(int i=0;i<57;++i)for(int j=i;j<57;++j)
            interval[i][j]=((U(1)<<(j-i+1))-1)<<i;
        out.open(argv[2],ios::binary);
        for(D=54;D<=56;++D)visit(0,0,0);
        return !out;
    }
    // For primitive five-patterns gcd(indices)=1 forces the reduced
    // denominator of t to be a square. Enumerate t=q/v^2 with its first
    // two positive roots v<w<=W. Integer arithmetic verifies every hit.
    for(int i=0;i<64;++i)if(!square(i*i))return 3;
    int W=atoi(argv[1]);
    for(int b=1;b<=15;++b)for(int w=2;w<=W;++w)for(int v=1;v<w;++v){
        int64_t diff=(int64_t)w*w-(int64_t)v*v;
        if(diff%b)continue;
        int64_t q=diff/b,A=(int64_t)v*v;
        U H=1;
        for(int i=1;i<=18;++i){
            if(!square(A+i*q))continue;
            if(i<b)break;
            H|=1u<<i;
        }
        if(__builtin_popcountll(H)<5)continue;
        // gcd(v,q)=1 makes q/v^2 reduced.
        int a=v,c=q%v;
        while(c){int z=a%c;a=c;c=z;}
        if(a==1)cout<<v<<" "<<q<<" "<<H<<"\n";
    }
}
'''
# Generate the mod-64 filter rather than relying on a handwritten constant.
src = src.replace("0x202021202030213",hex(sum(1<<i for i in {x*x%64 for x in range(64)})))
with TemporaryDirectory() as tmp:
    cpp,exe,out = (Path(tmp)/s for s in ("m.cpp","m","masks"))
    cpp.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    subprocess.run([str(exe),"masks",str(out)],input="".join("%d %d %d %d\n"%S for S in quads),text=True,check=True)
    masks = sorted(m for (m,) in struct.iter_unpack("=Q",out.read_bytes()))
    assert len(masks)==len(set(masks))==73366
    W = 3072
    raw = subprocess.check_output([str(exe),str(W)],text=True)

# Tabulate genuine short-pattern occurrences, identifying orientations and
# dilations only for classification. Each mask is counted once per class.
pats = {}
for r in combinations(range(1,19),4):
    T=(0,)+r
    pats[indexmask(T)] = canonical(T)
cset=set(classes)
assert cset=={canonical(S) for S in classes}
from functools import lru_cache
@lru_cache(None)
def extract(z):
    p=[i for i in range(1,19) if z>>i&1]
    return frozenset(pats[1+indexmask(v)] for v in combinations(p,4))
single=Counter(); before=Counter(); after=Counter(); individually=Counter()
owner=Counter(); counts=Counter(); rebuilt=hashlib.sha256(); tough={}
for m in masks:
    D=m.bit_length()-1
    weight=57-D
    sets=set()
    z=m
    while z:
        bit=z&-z; z-=bit
        sets.update(extract((m>>(bit.bit_length()-1))&((1<<19)-1)))
    assert sets
    certs=sorted(sets&cset)
    counts[D,"all"]+=1
    for S in sets:before[S]+=weight
    if certs:
        for S in certs: individually[S]+=weight
        S=certs[0]
        counts[D,"covered"]+=1
        owner[S]+=weight
        rebuilt.update(struct.pack("<QB",m,classes.index(S)))
    else:
        for S in sets:after[S]+=weight
        if len(sets)==1:
            S=next(iter(sets)); single[S]+=weight
            tough.setdefault(S,[i for i in range(57) if m>>i&1])
print("Mask-to-certificate map: hash of sorted covered (little-endian uint64 mask, uint8 zero-based class id):",rebuilt.hexdigest())
print("Span | normalized before, covered, left | positioned before, covered, left")
for D in (54,55,56):
    n,c=counts[D,"all"],counts[D,"covered"]
    print(D,(n,c,n-c),tuple((57-D)*x for x in (n,c,n-c)))
print("Certified class | positioned masks hit | assigned (lexicographically first certificate)")
for S in classes: print(S,individually[S],owner[S])
print("After five-pattern sieve: classes occurring",len(after),
      "indispensable classes (a surviving mask has no other short class)",len(single),
      "positioned masks with only one class",sum(single.values()))
print("Highest remaining coverage:",after.most_common(15))
print("Highest indispensable counts, with normalized 13-position witness:")
for S,n in single.most_common(10): print(S,n,tough[S])

# The bounded lists below are witnesses, NOT complete classifications.
# Score both orientations by using every increasing-AP oriented pattern,
# at every dilation and placement for which it can occur.
def sq(n):
    return n>=0 and isqrt(n)**2==n
from fractions import Fraction
from collections import defaultdict
slopes=defaultdict(set); unscaled=set()
for line in raw.splitlines():
    v,q,H=map(int,line.split())
    hit=[i for i in range(1,19) if H>>i&1]
    assert H==sum(1<<i for i in range(19) if sq(v*v+q*i))
    for r in combinations(hit,4):
        if gcd(*r)!=1:continue
        S=(0,)+r; C=canonical(S)
        if C not in before:continue
        assert C not in cset
        slopes[S].add(Fraction(q,v*v))
    unscaled.add((v,q))
best=0; witness=None; histogram=Counter(); tests=0
for S,ts in slopes.items():
    for t in ts:
        for g in range(1,56//S[-1]+1):
            n,d=(t/g).as_integer_ratio()
            for h in range(57-g*S[-1]):
                a=d*d-h*n*d; q=n*d
                H=tuple(i for i in range(57) if sq(a+q*i))
                assert all(h+g*i in H for i in S)
                tests+=1;histogram[len(H)]+=1
                if len(H)>best:
                    best=len(H);witness=(S,str(t),g,h,a,q,H)
print("Bound",W,"distinct slopes with five hits in 0..18",len(unscaled),
      "surviving primitive oriented pattern/slope pairs",sum(map(len,slopes.values())),
      "classes with exhibited point",len({canonical(S) for S in slopes}))
print("Scored placements",tests,"hit histogram",sorted(histogram.items()),"maximum",best,"witness",witness)
for C,n in after.most_common(10):
    print("Priority",C,"direct positive slopes",sorted(map(str,slopes.get(C,()))),
          "reflected positive slopes",sorted(map(str,slopes.get(reflection(C),()))))
```
