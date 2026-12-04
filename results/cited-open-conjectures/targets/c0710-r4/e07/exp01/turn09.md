```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, shutil, struct, subprocess

# Rebuild the mask universe after BOTH independently computed elliptic
# sieves. Keep the 11 five-pattern certificates separate, so that their
# incremental coverage is measured rather than attributed to a baseline.
qbits = int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
qbits |= int("80000000001000000000000000400000000000000000000000000000000000000000000040000000000000000000000000",16)
sbits = int("""
914048388031c900140122d6574c9b0844561349950e99322015709aab81a2e2c3461229bb052241ac08a3a62814887689011427254330622a548843855c09216bd5a8033470688102a6a3c524bb28d0e05694e2ecf2b8a636020c210280b0f50e313a8e16c04dee38908804568144c4928902d6661724482208469b7840184080088c049e4c5489a001d0a5ab48ab04d001221520482927140ae054e090c91049800112f26520c0d02e6260022897005396a91100017cd5108dc00140f33d8089a2863c504face02c33c12d00041db0155244828212648461e358108c92207801c8b754325965360000b3ab64415c90aa582b9e889150a7642444204901424b8a41847c2d8cc05112b04386b61254bf025f46bc0ca84eaa28443153045a28612006094f63445040b112cac112208916ce39002a83283386004940a1efaa0334258c84022c79311feda470d0128f0c109f014acc8c00c1027bfc40b3106b091db176201062c281f401708460800e00d265243a5ccd35045016035c2101011022be21b8a0cfb4103280e268518014757a798dc0e3955b46005a3042484169925865549401800c441b414a093a82c9100f938347c899c420a3ad2006488062c8b80de9b3a0cb95090db9e12e14d849ab1b8d63e90280d59bb3086a8dd940048242194469d61062cbbe800850605d0093a80c20c56b1a48517871448330435540d54c3d12a026e0162cc3409d07300437686488e7a62a0d8092973650040d17deaa71276b85838b846540844801429e93fd3b2d0a8c8c0ab5b746180ae3d244e704218960810045cacd0c50964061383905a0b36d053262896ac52c1830dd4016512d352b02cf865bbc920f1003ce8265c1eca284d7a61a759641319e3189277d79389de5e89925d363560d16d7aa639cb9e3b539d0ea79dd680fc1e119f34e237bb3b1c6c766cb85f23e351e5062487e210a59d6d036f76fb23b66d421759f76ff
""".strip(),16)
assert qbits.bit_count()==235 and sbits.bit_count()==2193

def mask(S):
    return sum(1<<i for i in S)
def indices(m):
    return tuple(i for i in range(m.bit_length()) if m>>i&1)
def reflect(S):
    return tuple(S[-1]-v for v in S[::-1])
def canon(S):
    g=gcd(*S)
    T=tuple(v//g for v in S)
    return min(T,reflect(T))

quads=[]; j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1: continue
        A,B=b*(d-c),c*(d-b)
        k=(d-b-c)**2
        if k:
            n=(k*k-16*A*B)**2
            e=16*k*(k+4*A)*(k+4*B)
            if n and 4*n!=k*e: continue
        if qbits>>j&1:
            for g in range(1,56//d+1):
                quads.extend((h,h+b*g,h+c*g,h+d*g) for h in range(57-d*g))
        j+=1
assert j==499

# Index the symmetric clauses by their outer pair: the 13-hit mask
# only requires 78 dictionary lookups, not 39,979 subset checks.
sext=defaultdict(set); j=0
for w in range(3,57):
    for u,v in combinations(range(1,w),2):
        if gcd(u,v,w)!=1: continue
        g0=1 if u%2==v%2==w%2 else 2
        if g0*w>56: continue
        if sbits>>j&1:
            for g in range(g0,56//w+1,g0):
                for h in range(57-g*w):
                    s=2*h+g*w
                    mid=mask([(s+sign*g*z)//2 for z in (u,v) for sign in (-1,1)])
                    sext[h,h+g*w].add(mid)
        j+=1
assert j==5632 and sum(map(len,sext.values()))==39979

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
using namespace std;
using U=uint64_t;
U forbid4[57][57][57], interval[57][57];
const int ord[]={0,12,1,11,2,10,3,9,4,8,5,7,6};
const int gap[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
int x[13],D;
void visit(int k,U mask,U banned){
    if(k==13){fwrite(&mask,sizeof mask,1,stdout);return;}
    int j=ord[k],lo=(j==12?D:0),hi=(j==0?0:D);
    for(int i=0;i<k;++i){
        int l=ord[i];
        if(l<j)lo=max(lo,x[i]+gap[j-l+1]);
        else hi=min(hi,x[i]-gap[l-j+1]);
    }
    if(lo>hi)return;
    for(U c=interval[lo][hi]&~banned;c;c&=c-1){
        int z=__builtin_ctzll(c);
        U nb=banned;
        if(k<12)for(int i=1;i<k;++i)for(int l=0;l<i;++l)
            nb|=forbid4[z][x[i]][x[l]];
        x[k]=z;visit(k+1,mask|(U(1)<<z),nb);
    }
}
int main(){
    array<int,4> v;
    while(cin>>v[0]>>v[1]>>v[2]>>v[3]){
        do{forbid4[v[0]][v[1]][v[2]]|=U(1)<<v[3];}
        while(next_permutation(v.begin(),v.end()));
    }
    for(int i=0;i<57;++i)for(int j=i;j<57;++j)
        interval[i][j]=((U(1)<<(j-i+1))-1)<<i;
    for(D=54;D<=56;++D)visit(0,0,0);
    return ferror(stdout);
}
'''
with TemporaryDirectory() as tmp:
    cpp,exe=Path(tmp)/"m.cpp",Path(tmp)/"m"
    cpp.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
    raw=subprocess.check_output([str(exe)],input="".join("%d %d %d %d\n"%q for q in quads).encode())
universe=sorted(m for (m,) in struct.iter_unpack("=Q",raw))

classes=[(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),
         (0,1,8,10,16),(0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),
         (0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)]
certset=set(classes)
@lru_cache(None)
def extract(z):
    return frozenset(canon((0,)+s) for s in combinations(indices(z&~1),4))
def patterns(m,I):
    out=set()
    for i in I:
        out.update(extract((m>>i)&((1<<19)-1)))
    return frozenset(out)

# Speed up the six-clause test by splitting according to the particular
# middle pair of difference g*v. Then only a single AND is needed for
# all possible fourth-pair indices. No extrapolation from p-adic tests.
sixlookup={}
for (h,k),mids in sext.items():
    out=defaultdict(list)
    for mid in sorted(mids):
        a,b,c,d=indices(mid)
        out[a,d].append((1<<b)|(1<<c))
    sixlookup[h,k]=out
def forbidden_six(m,I):
    for i,h in enumerate(I):
        for j in range(i+5,len(I)):
            k=I[j]; lookup=sixlookup.get((h,k))
            if not lookup:continue
            for z in range(i+1,j-2):
                a=I[z]; d=h+k-a
                if a>=d:break
                if not (m>>d&1):continue
                if any(m&mid==mid for mid in lookup.get((a,d),())):return True
    return False

stage=Counter(); assigned=Counter(); individual=Counter()
ownerhash=hashlib.sha256(); remain=[]; incidence=[]; coverage=Counter()
single=Counter(); example={}; spectrum=Counter(); beforefive=Counter()
for m in universe:
    I=indices(m); D=I[-1]; wt=57-D
    stage[D,0]+=1
    if forbidden_six(m,I):continue
    stage[D,1]+=1
    pats=patterns(m,I)
    for C in pats:beforefive[C]+=wt
    certs=certset&pats
    if certs:
        for C in certs:individual[C]+=wt
        C=min(certs);assigned[C]+=wt
        ownerhash.update(struct.pack("<QB",m,classes.index(C)))
        continue
    stage[D,2]+=1
    remain.append(m);incidence.append(pats)
    spectrum[len(pats)]+=wt
    for C in pats:coverage[C]+=wt
    if len(pats)==1:
        C=next(iter(pats));single[C]+=wt;example.setdefault(C,I)
print("Conditional baseline uses supplied Q(54) and 52-window rigidity.")
print("Quartet clauses:",len(quads),"symmetric-six clauses:",sum(map(len,sext.values())))
print("Span | normalized after 4, after 4+6, after 4+6+5 | positioned in same order")
for D in (54,55,56):
    v=[stage[D,i] for i in range(3)]
    print(D,v,[(57-D)*n for n in v])
print("Totals normalized",[sum(stage[D,i] for D in (54,55,56)) for i in range(3)],
      "positioned",[sum((57-D)*stage[D,i] for D in (54,55,56)) for i in range(3)])
print("Five-certificate map SHA256",ownerhash.hexdigest(),"class | covered individually | assigned")
for C in classes:print(C,individual[C],assigned[C])
print("Unresolved SHA256 of sorted little-endian uint64 masks:",
      hashlib.sha256(b"".join(struct.pack("<Q",m) for m in remain)).hexdigest())
print("Remaining classes",len(coverage),"indispensable",len(single),
      "positioned remaining by number of available distinct short classes",sorted(spectrum.items()))
print("Top unresolved classes | positioned coverage | indispensable masks")
for C,n in coverage.most_common(24):print(C,n,single[C])
print("Top unavoidable classifications | exclusive positioned masks | witness")
for C,n in single.most_common(12):print(C,n,example[C])

# A constructive set-cover upper bound and a disjoint-row lower bound
# describe how many independent classifications a universal proof needs.
# These numbers are not arithmetic exclusions.
if incidence:
    assert all(incidence)
    rows=sorted(set(incidence),key=lambda r:(len(r),tuple(sorted(r))))
    required=set(single)
    rows=[r for r in rows if not r&required]
    disjoint=set(); packing=0
    for r in rows:
        if not disjoint&r:disjoint.update(r);packing+=1
    pending=rows[:]; greedy=[]
    while pending:
        cnt=Counter(C for r in pending for C in r)
        C=min(cnt,key=lambda c:(-cnt[c],c))
        greedy.append(C);pending=[r for r in pending if C not in r]
    print("Additional complete class lists needed: at least",len(required)+packing,
          "at most",len(required)+len(greedy),"by combinatorial coverage only")
    print("First greedy choices beyond forced classes:",greedy[:12])
if len(remain)<=100:
    print("All unresolved normalized mask integers:",remain)
```
