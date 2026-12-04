```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, shutil, struct, subprocess

qbits=int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
qbits|=int("80000000001000000000000000400000000000000000000000000000000000000000000040000000000000000000000000",16)
sbits=int("914048388031c900140122d6574c9b0844561349950e99322015709aab81a2e2c3461229bb052241ac08a3a62814887689011427254330622a548843855c09216bd5a8033470688102a6a3c524bb28d0e05694e2ecf2b8a636020c210280b0f50e313a8e16c04dee38908804568144c4928902d6661724482208469b7840184080088c049e4c5489a001d0a5ab48ab04d001221520482927140ae054e090c91049800112f26520c0d02e6260022897005396a91100017cd5108dc00140f33d8089a2863c504face02c33c12d00041db0155244828212648461e358108c92207801c8b754325965360000b3ab64415c90aa582b9e889150a7642444204901424b8a41847c2d8cc05112b04386b61254bf025f46bc0ca84eaa28443153045a28612006094f63445040b112cac112208916ce39002a83283386004940a1efaa0334258c84022c79311feda470d0128f0c109f014acc8c00c1027bfc40b3106b091db176201062c281f401708460800e00d265243a5ccd35045016035c2101011022be21b8a0cfb4103280e268518014757a798dc0e3955b46005a3042484169925865549401800c441b414a093a82c9100f938347c899c420a3ad2006488062c8b80de9b3a0cb95090db9e12e14d849ab1b8d63e90280d59bb3086a8dd940048242194469d61062cbbe800850605d0093a80c20c56b1a48517871448330435540d54c3d12a026e0162cc3409d07300437686488e7a62a0d8092973650040d17deaa71276b85838b846540844801429e93fd3b2d0a8c8c0ab5b746180ae3d244e704218960810045cacd0c50964061383905a0b36d053262896ac52c1830dd4016512d352b02cf865bbc920f1003ce8265c1eca284d7a61a759641319e3189277d79389de5e89925d363560d16d7aa639cb9e3b539d0ea79dd680fc1e119f34e237bb3b1c6c766cb85f23e351e5062487e210a59d6d036f76fb23b66d421759f76ff",16)
classes=[
 (0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
 (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
 (0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,7,9,11,18),(0,5,6,7,12),
 (0,3,8,13,16),(0,4,7,10,14),(0,5,7,9,14),(0,1,6,11,12),(0,1,3,7,15)]
idx={S:i for i,S in enumerate(classes)}
def reflect(S):return tuple(S[-1]-v for v in reversed(S))
def canon(S):
    g=gcd(*S)
    T=tuple(v//g for v in S)
    return min(T,reflect(T))
def indices(m):return tuple(i for i in range(m.bit_length()) if m>>i&1)
def mask(I):return sum(1<<i for i in I)
four=set();quads=[];j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1:continue
        A,B=b*(d-c),c*(d-b);u=(d-b-c)**2
        if u:
            n=(u*u-16*A*B)**2
            den=16*u*(u+4*A)*(u+4*B)
            if n and 4*n!=u*den:continue
        if qbits>>j&1:
            four.add((0,b,c,d))
            for g in range(1,56//d+1):
                quads.extend((h,h+b*g,h+c*g,h+d*g) for h in range(57-g*d))
        j+=1
assert j==499 and len(quads)==9048
short4={S for S in four if S[-1]<=18}
assert short4=={reflect(S) for S in short4}
def from_four(S):
    for T in combinations(S,4):
        t=tuple(i-T[0] for i in T)
        if canon(t) in short4:return True
    return False
diffs=[];j=0
for w in range(3,57):
    for u,v in combinations(range(1,w),2):
        if gcd(u,v,w)!=1:continue
        step=1 if u%2==v%2==w%2 else 2
        if step*w>56:continue
        if sbits>>j&1:
            diffs.extend((g*u,g*v,g*w) for g in range(step,56//w+1,step))
        j+=1
assert j==5632 and sum(57-w for u,v,w in diffs)==39979
allshort=Counter(canon((0,)+s) for s in combinations(range(1,19),4))
unbounded={S for S in allshort if S not in idx and not from_four(S)}
category=lambda S:"quartet" if from_four(S) else "twist" if S in idx and idx[S]<11 else "common rank one" if S in idx else "bounded only"
nc=Counter();no=Counter()
for S,n in allshort.items():
    c=category(S);nc[c]+=1;no[c]+=n
assert len(unbounded)==976 and sum(no.values())==3060
print("Partition of ALL short five-patterns: category | primitive reflection classes | oriented normalized shapes",flush=True)
for c in nc:print(c,nc[c],no[c])

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
U forb[57][57][57],six[57][57],iv[57][57];
int ord[]={0,12,1,11,2,10,3,9,4,8,5,7,6},gap[]={0,0,1,2,4,7,12,15,22,26,35,40,52,54};
int pos[13],D;
bool passes(){
    U seen[113]={},bad[113]={};
    for(int i=1;i<13;++i)for(int j=0;j<i;++j){
        int s=pos[i]+pos[j],d=abs(pos[i]-pos[j]);
        U bit=U(1)<<d;
        if(bad[s]&bit)return false;
        for(U z=seen[s];z;z&=z-1)bad[s]|=six[d][__builtin_ctzll(z)];
        seen[s]|=bit;
    }
    return true;
}
void visit(int k,U mask,U banned){
    if(k==13){if(passes())fwrite(&mask,sizeof mask,1,stdout);return;}
    int j=ord[k],lo=(j==12?D:0),hi=(j==0?0:D);
    for(int i=0;i<k;++i){
        int l=ord[i];
        if(l<j)lo=max(lo,pos[i]+gap[j-l+1]);
        else hi=min(hi,pos[i]-gap[l-j+1]);
    }
    if(lo>hi)return;
    for(U c=iv[lo][hi]&~banned;c;c&=c-1){
        int z=__builtin_ctzll(c);U nb=banned;
        if(k<12)for(int i=1;i<k;++i)for(int l=0;l<i;++l)nb|=forb[z][pos[i]][pos[l]];
        pos[k]=z;visit(k+1,mask|(U(1)<<z),nb);
    }
}
int main(int argc,char**argv){
    if(argc>1){
        int W=atoi(argv[1]); vector<char> sq(19*W+1);
        for(int i=1;i*i<=19*W;++i)sq[i*i]=1;
        for(int v=1;v*v<=W;++v)for(int b=1;b<=15;++b)
            for(int w=1;w*w<=v*v+b*W;++w){
                int diff=w*w-v*v;
                if(!diff || diff%b || abs(diff)>b*W)continue;
                int q=diff/b;
                if(gcd(q,v)!=1)continue;
                int H=1;
                for(int i=1;i<=18;++i){
                    int z=v*v+i*q;
                    if(z>0 && sq[z])H|=1<<i;
                }
                if(__builtin_popcount((unsigned)H)>=5 && __builtin_ctz((unsigned)(H-1))==b)
                    printf("%d %d %d\n",v,q,H);
            }
        return 0;
    }
    int nq,ns;cin>>nq>>ns;
    for(int i=0;i<nq;++i){
        array<int,4> v;for(int &x:v)cin>>x;
        do{forb[v[0]][v[1]][v[2]]|=U(1)<<v[3];}while(next_permutation(v.begin(),v.end()));
    }
    for(int i=0;i<ns;++i){
        array<int,3> v;for(int &x:v)cin>>x;
        do{six[v[0]][v[1]]|=U(1)<<v[2];}while(next_permutation(v.begin(),v.end()));
    }
    for(int i=0;i<57;++i)for(int j=i;j<57;++j)iv[i][j]=((U(1)<<(j-i+1))-1)<<i;
    for(D=54;D<=56;++D)visit(0,0,0);
    return ferror(stdout);
}
'''
with TemporaryDirectory() as tmp:
    cpp,exe=Path(tmp)/"m.cpp",Path(tmp)/"m"
    cpp.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    arg=f"{len(quads)} {len(diffs)}\n"+"".join(" ".join(map(str,S))+"\n" for S in quads+diffs)
    raw=subprocess.check_output([str(exe)],input=arg.encode())
    base=sorted(m for (m,) in struct.iter_unpack("=Q",raw))
    # The largest witnessed H(t) in the two independent rank-one runs
    # was 152881. If we independently recover 90 distinct pairs below
    # that ceiling, cardinality accounts for every pair up to 2^256.
    small=subprocess.check_output([str(exe),"152881"],text=True)
assert len(base)==len(set(base))==36332
@lru_cache(None)
def extract(z):
    return frozenset(canon((0,)+s) for s in combinations(indices(z&~1),4))
def patterns(m):
    return set().union(*(extract((m>>h)&((1<<19)-1)) for h in indices(m)))
stage=Counter();owned=Counter();individual=Counter()
ownerhash=hashlib.sha256();oldremain=hashlib.sha256();newremain=hashlib.sha256()
weights=Counter();single=Counter();witness={};rows=set()
for m in base:
    D=m.bit_length()-1;w=57-D;stage[D,0]+=1
    pats=patterns(m);assert pats
    old={S for S in pats if S in idx and idx[S]<11}
    new={S for S in pats if S in idx and idx[S]>=11}
    if not old:
        stage[D,1]+=1;oldremain.update(struct.pack("<Q",m))
    for S in old|new:individual[S]+=w
    if old or new:
        # Keep the old 11 assignments stable, then assign to new classes.
        S=min(old or new)
        owned[S]+=w
        ownerhash.update(struct.pack("<QB",m,idx[S]))
    else:
        stage[D,2]+=1;newremain.update(struct.pack("<Q",m))
        assert pats<=unbounded
        rows.add(frozenset(pats))
        for S in pats:weights[S]+=w
        if len(pats)==1:
            S=next(iter(pats));single[S]+=w;witness.setdefault(S,indices(m))
assert oldremain.hexdigest()=="a759b1fad8b5c80f1a18febeb29099d5b9cfb156781351653500fc6169c0550f"
print("Conditional coverage: span | normalized baseline, after 11, after 21 | positioned")
for D in (54,55,56):
    counts=[stage[D,i] for i in range(3)]
    print(D,counts,[n*(57-D) for n in counts])
print("Totals:",[sum(stage[D,i] for D in (54,55,56)) for i in range(3)],
      [sum((57-D)*stage[D,i] for D in (54,55,56)) for i in range(3)])
print("Assigned map (sorted <QB, class id zero-based as listed):",ownerhash.hexdigest(),
      "unresolved sorted <Q:",newremain.hexdigest())
print("New ten five-pattern certificates: individually matched / newly assigned positioned masks")
for S in classes[11:]:print(S,individual[S],owned[S])
remaining=sorted((r for r in rows if not r&single.keys()),key=lambda r:(len(r),tuple(sorted(r))))
used=set();packed=0
for r in remaining:
    if not r&used:used.update(r);packed+=1
greedy=0
while remaining:
    n=Counter(S for r in remaining for S in r);S=min(n,key=lambda v:(-n[v],v))
    remaining=[r for r in remaining if S not in r];greedy+=1
print("Remaining occurring, forced, exclusively covered positioned, lower/upper additional class-cover size:",
      len(weights),len(single),sum(single.values()),len(single)+packed,len(single)+greedy)
print("Top coverage:",weights.most_common(5),"top forced class and witness:",
      [(S,n,witness[S]) for S,n in single.most_common(1)])

def square(n):return n>=0 and isqrt(n)**2==n
pairs=set()
for line in small.splitlines():
    v,q,m=map(int,line.split());t=Fraction(q,v*v)
    assert m==mask(i for i in range(19) if v*v+q*i>0 and square(v*v+q*i))
    for s in combinations(indices(m)[1:],4):
        S=(0,)+s
        if S in unbounded:pairs.add((S,t))
assert len(pairs)==90
pairsdigest=hashlib.sha256("".join(",".join(map(str,S))+f":{t.numerator}/{t.denominator}\n"
                                  for S,t in sorted(pairs)).encode("ascii")).hexdigest()
tied=Counter();hist=Counter()
for S,t in pairs:
    for k in range(1,56//S[-1]+1):
        n,d=(t/k).as_integer_ratio()
        # Clear by d^2, then discard a common SQUARE factor only.
        r=next(z for z in range(isqrt(d),0,-1) if d%(z*z)==0)
        for h in range(57-k*S[-1]):
            a,q=(d*d-h*n*d)//(r*r),n*d//(r*r)
            if q<0:a,q=a+56*q,-q
            H=tuple(i for i in range(57) if square(a+q*i));hist[len(H)]+=1
            if len(H)>=12:tied[a,q]+=1
assert sum(hist.values())==7410 and max(hist)==12
print("Independent recovery of all 90 signed pairs: SHA256 of sorted 'offsets:n/d\\n'",pairsdigest)
print("Placement histogram:",sorted(hist.items()))
print("ALL distinct ties after reversal and removal of common square factor: (a,q), multiplicity")
print(sorted(tied.items()))
print("No height cutoff uses Q(54) or 52-rigidity here: three disjoint blocks of 19 force a five-pattern.")
print("If q>0 and y is largest hit root, H(t)<=y^2/gcd(a,q) at either normalized endpoint,",
      "since the selected span is >=4 times its dilation. Hence every 13-hit example requires y>2^128.")
print("Absolute integer lower bounds on largest root and positive q (12 gaps between distinct roots):",
      (1<<128)+1,(12*(2*((1<<128)+1)-12)+55)//56)
```
