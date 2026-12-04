```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Resolve the 163 anchor slices without constructing a separate large BDD
# for each. A clause forbids B from containing a particular set of types
# that supplies an equal-sum exchange. A may supply a NONZERO common sum.
H = tuple((4+t) << (j-2) for j in range(2,17) for t in range(4)
          if (4+t) << (j-2) > 4)
opts = []
for j in range(10):
    bucket = [v for v in H if v.bit_length()==j+1]
    opts.append([(t,len(t),sum((v>>(j-1))&1 for v in t) if j>=1 else 0,
                  sum((v>>(j-2))&1 for v in t) if j>=2 else 0)
                 for z in range(len(bucket)+1) for t in combinations(bucket,z)])
@lru_cache(None)
def anchors(j,k,c,d):
    if j<0: return [()] if k==c==d==0 else []
    if not 0<=k<=4*(j+1): return []
    target=sum((v>>j)&1 for v in (1,2,3,4))
    return [s+t for t,h,p,q in opts[j] if (c+h-target)%4==0
            for s in anchors(j-1,k-h,(d+p)%4,q%4)]
As=sorted(anchors(9,20,0,0))
assert len(As)==163

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U mask=(1u<<17)-1;
U add(U a,U b){return a^b^(((a&b)&mask)<<17);}
vector<pair<U,int>> A;
vector<U> B;
unordered_set<U> sums[6],covered;
int sel[10],K,D;
void left(int i,int n,U s){
    sums[n].insert(s);
    if(n==K)return;
    for(int j=i;j<(int)A.size();j++){
        U z=s;
        for(int m=1;m<=min(A[j].second,K-n);m++){
            z=add(z,A[j].first);left(j+1,n+m,z);
        }
    }
}
bool has(int i,int d,int n,U s){
    if(n+d-i>K+4)return false;
    if(i==d){
        // B has the singleton 0, which we can include or omit.
        for(int x=max(0,n-4);x<=min(K,n-3);x++)
            if(sums[x].count(s))return true;
        return false;
    }
    U z=s;
    for(int m=1;m<=3;m++){
        z=add(z,B[sel[i]]);
        if(has(i+1,d,n+m,z))return true;
    }
    return false;
}
void subsets(int i,int depth,int d,U set){
    if(depth<d){
        for(int j=i;j<=(int)B.size()-(d-depth);j++){
            sel[depth]=j;subsets(j+1,depth+1,d,set|(U(1)<<j));
        }
        return;
    }
    for(int j=0;j<d;j++)
        if(covered.count(set^(U(1)<<sel[j]))){covered.insert(set);return;}
    if(has(0,d,0,0)){
        covered.insert(set);
        cout<<set<<"\n";
    }
}
int main(int argc,char**argv){
    K=atoi(argv[1]);D=atoi(argv[2]);
    for(int i=1;i<=4;i++)A.push_back({U(i),1});
    for(int i=3;i<23;i++)A.push_back({U(atoi(argv[i])),3});
    for(int i=23;i<argc;i++)B.push_back(atoi(argv[i]));
    left(0,0,0);
    for(int d=1;d<=min({D,K+4,(int)B.size()});d++)subsets(0,0,d,0);
}
'''
def perms(sign):
    return [[sum(((((s>>(2*i))&3)+sign*((t>>(2-i))&1))%4)<<(2*i)
                 for i in range(3)) for s in range(64)] for t in range(8)]
minus,plus=perms(-1),perms(1)
def unrestricted(A,B):
    a=Counter({v:3 for v in A})+Counter((1,2,3,4))
    b=Counter({v:3 for v in B})+Counter((0,))
    assert sum(a.values())==64 and sum(b.values())==55 and not(a.keys()&b.keys())
    assert all(sum(n*((v>>i)&1) for v,n in a.items())%4==0 for i in range(17))
    d=[1]+[0]*63
    e=d[:]
    for j in reversed(range(17)):
        for inside,terms in ((True,a),(False,b)):
            for v,n in terms.items():
                if max(v.bit_length()-1,0)!=j: continue
                tag=(v<<2)>>j
                perm,shift=(plus[tag],64) if inside else (minus[tag],1)
                for _ in range(n):
                    d=[z|(d[t]<<shift) for z,t in zip(d,perm)]
                    e=[z+(e[t]<<120) for z,t in zip(e,minus[tag])]
        d=d[::4]+[0]*48
        e=e[::4]+[0]*48
    x=next((x for x in range(52) if (d[0]>>(65*x+4))&1),52)
    n=(e[0]>>(68*120))&((1<<120)-1)
    assert bool(n)==(x<52)
    return x,n

start=monotonic()
card=CardEnc.equals(list(range(1,40)),bound=18,encoding=EncType.seqcounter).clauses
resolved=[]
survive=[]
checks=Counter()
separated=tuple(v for v in H if v%1024==0)[:18]
assert len(separated)==18
with TemporaryDirectory() as tmp:
    f=Path(tmp)/"clauses.cc"
    exe=Path(tmp)/"clauses"
    f.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    def blockers(A,P,D):
        out=subprocess.check_output([str(exe),"5",str(D),*map(str,A),*map(str,P)],text=True)
        return [[v for j,v in enumerate(P) if int(line)&(1<<j)]
                for line in out.splitlines()]
    # Test the as-yet unresolved slices first.
    for i in list(range(19,151))+list(range(152,163))+list(range(19))+[151]:
        if monotonic()-start>244: break
        A=As[i]
        P=tuple(v for v in H if v not in A)
        idx={v:j+1 for j,v in enumerate(P)}
        rounds=0
        with Solver(name="cadical195",bootstrap_with=card) as sat:
            cuts=blockers(A,P,4)
            for c in cuts: sat.add_clause([-idx[v] for v in c])
            while monotonic()-start<246:
                if not sat.solve():
                    resolved.append(i)
                    if len(resolved)<=2 or len(resolved)%25==0:
                        print("exhausted",len(resolved),"slices; latest index",i,
                              "initial clauses",len(cuts),"refinements",rounds,flush=True)
                    break
                m=set(sat.get_model())
                B=tuple(v for v in P if idx[v] in m)
                x,n=unrestricted(A,B)
                checks[x]+=1
                if x>5:
                    survive.append((i,x,n))
                    print("cutoff-5 survivor: min x",x,"indexed N68",n,
                          "tripled A",A,"tripled B",B,
                          "singleton A=1,2,3,4 and singleton B=0",flush=True)
                    break
                # Enumerate inclusion-minimal blockers on this B, allowing
                # all nine added terms to have distinct types.
                extra=blockers(A,B,9)
                assert extra
                for c in extra: sat.add_clause([-idx[v] for v in c])
                rounds+=1
                if rounds==25:
                    print("unresolved at refinement limit, anchor",i,flush=True)
                    break
        if survive and survive[-1][1]==52: break
print("resolved anchor slices",len(resolved),"of 163; distinct resolved splits",
      len(resolved)*comb(39,18),"survivors",survive,
      "unrestricted checks on sparse-clause survivors",sorted(checks.items()),flush=True)
if resolved:
    A=As[resolved[0]]
    x,n=unrestricted(A,separated)
    assert x==5
    print("sharpness witness: min x",x,"indexed N68",n,"tripled A",A,
          "tripled B",separated,"singletons A=(1,2,3,4), B=(0,)",flush=True)
```
