```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Remove the ten-coordinate restriction on A. Its 20 tripled types may
# occupy any of the 17 coordinates. The five singleton assignments remain
# A=(1,2,3,4), B=(0). Coordinate 0 forces both high types 5 and 7 into A:
# its sum is 2 + 3*(indicator(5)+indicator(7)). In particular, removing
# (1,4,5,5,5) always supplies a five-term sum of zero.
start = monotonic()
H = tuple((4+t) << (j-2) for j in range(2,17) for t in range(4)
          if (4+t) << (j-2) > 4)
idx = {v:i+1 for i,v in enumerate(H)}
P = tuple(v for v in H if v not in (5,7))
assert len(H)==59
opts = []
for j in range(17):
    bucket = tuple(v for v in H if v.bit_length()==j+1)
    opts.append([(len(s),sum((v>>(j-1))&1 for v in s) if j>=1 else 0,
                  sum((v>>(j-2))&1 for v in s) if j>=2 else 0)
                 for n in range(len(bucket)+1) for s in combinations(bucket,n)])
@lru_cache(None)
def anchors(j,k,c,d):
    if j<0: return int(k==c==d==0)
    if not 0<=k<=4*(j+1): return 0
    inc = sum((v>>j)&1 for v in (1,2,3,4))
    return sum(anchors(j-1,k-n,(d+p)%4,q%4)
               for n,p,q in opts[j] if (n+c-inc)%4==0)
na = anchors(16,20,0,0)
print("complete pure-anchor family: anchors",na,"splits",na*comb(39,18),flush=True)

# Generate sound exchange clauses simultaneously for every anchor. Search
# both sides' sums, allowing the fixed part of A plus ONE optional A type
# and up to four B types anywhere; a common sum need not be zero.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U fixedbit=U(1)<<63, low=(1<<17)-1;
U add(U a,U b){return a^b^(((a&b)&low)<<17);}
unordered_map<U,U> sums[6],covered;
vector<int>P;
vector<pair<int,int>> A={{1,1},{2,1},{3,1},{4,1},{5,3},{7,3}};
void gen(int i,int n,U s,U flag){
    sums[n][s]|=flag;
    if(n==5)return;
    for(int j=i;j<(int)A.size();j++){
        U z=s;
        for(int m=1;m<=min(5-n,A[j].second);m++){
            z=add(z,A[j].first);gen(j+1,n+m,z,flag);
        }
    }
}
int sel[4];
U hits(int d,int i,int n,U s){
    if(n+d-i>9)return 0;
    if(i==d){
        U z=0;
        for(int x=max(0,n-4);x<=min(5,n-3);x++){
            auto it=sums[x].find(s);
            if(it!=sums[x].end())z|=it->second;
        }
        return z;
    }
    U z=0,t=s;
    for(int m=1;m<=3;m++){
        t=add(t,P[sel[i]]);z|=hits(d,i+1,n+m,t);
        if(z&fixedbit)return fixedbit;
    }
    return z;
}
void subsets(int d,int i,int j,U set){
    if(i<d){
        for(int k=j;k<=(int)P.size()-(d-i);k++){
            sel[i]=k;subsets(d,i+1,k+1,set|(U(1)<<k));
        }
        return;
    }
    U old=0;
    for(int k=0;k<d;k++){
        auto it=covered.find(set^(U(1)<<sel[k]));
        if(it!=covered.end())old|=it->second;
    }
    if(old&fixedbit){covered[set]=fixedbit;return;}
    U flags=hits(d,0,0,0);
    if(flags&fixedbit){
        covered[set]=fixedbit;cout<<set<<" "<<fixedbit<<"\n";
    }else{
        flags&=~set; // One type cannot be on both sides.
        if(old|flags)covered[set]=old|flags;
        flags&=~old;
        if(flags)cout<<set<<" "<<flags<<"\n";
    }
}
int main(int argc,char**argv){
    for(int i=1;i<argc;i++)P.push_back(atoi(argv[i]));
    gen(0,0,0,fixedbit);
    for(int i=0;i<(int)P.size();i++){
        U s=0;
        for(int m=1;m<=3;m++){
            s=add(s,P[i]);gen(0,m,s,U(1)<<i);
        }
    }
    for(int d=1;d<=4;d++)subsets(d,0,0,0);
}
'''
def perms(sign):
    return [[sum(((((s>>(2*i))&3)+sign*((t>>(2-i))&1))%4)<<(2*i)
                 for i in range(3)) for s in range(64)] for t in range(8)]
minus,plus=perms(-1),perms(1)
rng=Random(170009)
def check(A,B):
    a=Counter({v:3 for v in A})+Counter((1,2,3,4))
    b=Counter({v:3 for v in B})+Counter((0,))
    assert sum(a.values())==64 and sum(b.values())==55 and not(a.keys()&b.keys())
    assert all(sum(n*((v>>i)&1) for v,n in a.items())%4==0 for i in range(17))
    d=[1]+[0]*63
    e=d[:]
    trace=[]
    for j in reversed(range(17)):
        rows=[]
        for inside,terms in ((True,a),(False,b)):
            for v,n in terms.items():
                if max(v.bit_length()-1,0)!=j: continue
                tag=(v<<2)>>j
                perm,shift=(plus[tag],64) if inside else (minus[tag],1)
                for _ in range(n):
                    rows.append((v,inside,perm,shift,d))
                    d=[z|(d[t]<<shift) for z,t in zip(d,perm)]
                    e=[z+(e[t]<<120) for z,t in zip(e,minus[tag])]
        trace.append(rows)
        d=d[::4]+[0]*48
        e=e[::4]+[0]*48
    layers=[x for x in range(52) if (d[0]>>(65*x+4))&1]
    n68=(e[0]>>(68*120))&((1<<120)-1)
    assert bool(n68)==bool(layers)
    return layers,n68,trace

def paths(trace,x):
    seen=set()
    for trial in range(28):
        pos,s=65*x+4,0
        L=[]; U=[]
        for rows in reversed(trace):
            s*=4
            for v,inside,perm,shift,d in reversed(rows):
                skip=(d[s]>>pos)&1
                take=pos>=shift and (d[perm[s]]>>(pos-shift))&1
                if take and (not skip or trial==1 or (trial>1 and rng.getrandbits(1))):
                    (L if inside else U).append(v)
                    pos,s=pos-shift,perm[s]
                else: assert skip
        assert (pos,s,len(L),len(U))==(0,0,x,x+4)
        assert all((sum((v>>j)&1 for v in L)-sum((v>>j)&1 for v in U))%4==0
                   for j in range(17))
        seen.add((tuple(sorted(L)),tuple(sorted(U))))
    return seen

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

pool=IDPool(start_from=119)
sat=Solver(name="cadical195")
for off,req in ((0,20),(59,18)):
    sat.append_formula(CardEnc.equals([off+i for i in range(1,60)],bound=req,
                                      vpool=pool,encoding=EncType.seqcounter).clauses)
for i in idx.values(): sat.add_clause([-i,-59-i])
for j in range(17):
    vs=[v for v in H if (v>>j)&1]
    target=sum((v>>j)&1 for v in (1,2,3,4))
    for m in range(1<<len(vs)):
        if (m.bit_count()-target)%4:
            sat.add_clause([-idx[v] if (m>>i)&1 else idx[v] for i,v in enumerate(vs)])
for v in (5,7): sat.add_clause([idx[v]])

clauses=set()
def cut(lits):
    t=tuple(sorted(set(lits)))
    if t not in clauses:
        clauses.add(t)
        sat.add_clause(list(t))

def lift(L,B):
    u=0
    for v in L+B:u|=v
    lo=(u&-u).bit_length()-1
    w=u.bit_length()-lo
    for rev in (False,True):
        f={v:v>>lo for v in set(L+B)}
        if rev: f={v:int(format(z,"0%db"%w)[::-1],2) for v,z in f.items()}
        for shift in range(18-w):
            l=Counter(f[v]<<shift for v in L)
            b=Counter(f[v]<<shift for v in B)
            if any(not (v in idx and n<=3 or v in (1,2,3,4) and n==1)
                   for v,n in l.items()):continue
            if any(not (v in idx and n<=3 or v==0 and n==1)
                   for v,n in b.items()):continue
            if l.keys()&b.keys() or 5 in b or 7 in b:continue
            cut([-idx[v] for v in l if v in idx and v not in (5,7)]
                +[-59-idx[v] for v in b if v in idx])

with TemporaryDirectory() as tmp:
    f=Path(tmp)/"forced.cc"
    exe=Path(tmp)/"forced"
    f.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    raw=subprocess.check_output([str(exe),*map(str,P)],text=True)
    for line in raw.splitlines():
        s,z=map(int,line.split())
        right=[-59-idx[P[i]] for i in bits(s)]
        if z>>63: cut(right)
        else:
            for i in bits(z): cut(right+[-idx[P[i]]])
print("universal sparse cutoff-5 clauses",len(clauses),flush=True)
maxx=-1
hist=Counter()
done=False
for K in (5,6,7,8,10,12,16,24,51):
    while monotonic()-start<246:
        sat.conf_budget(30000)
        ans=sat.solve_limited()
        if ans is None:
            continue
        if not ans:
            print("UNSAT at cutoff",K,": all",na*comb(39,18),
                  "splits admit an exchange at this cutoff",flush=True)
            done=True
            break
        m=set(sat.get_model())
        A=tuple(v for v in H if idx[v] in m)
        B=tuple(v for v in H if 59+idx[v] in m)
        layers,n68,tr=check(A,B)
        x=layers[0] if layers else 52
        hist[x]+=1
        if x>maxx:
            maxx=x
            print("new maximum minimum x",x,"all layers",layers,"indexed N68",n68,
                  "tripled A",A,"tripled B",B,"singletons A=1,2,3,4; B=0",flush=True)
        if x==52:
            done=True
            break
        if x>K:
            print("verified survivor of cutoff",K,"minimum x",x,flush=True)
            break
        before=len(clauses)
        for t in layers:
            if t>K: break
            for L,U in paths(tr,t):lift(L,U)
        assert len(clauses)>before
    if done or monotonic()-start>=246: break
print("unrestricted indexed checks by minimum x",sorted(hist.items()),
      "final clauses",len(clauses),"exhausted or exact zero found",done,flush=True)
sat.delete()
```
