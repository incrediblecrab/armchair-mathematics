```python
from itertools import combinations
from collections import Counter
from math import isqrt, comb
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from time import monotonic
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

start=monotonic()
# Retain only the quartet families actually used in the reversed sieve.
qs=[
(1,50,51),(1,4,5),(1,3,4),(1,6,7),(1,8,9),(3,11,14),(2,11,13),
(6,11,17),(5,8,13),(10,11,21),(3,7,10),(3,4,7),(7,22,29),(3,5,8),
(1,5,6),(7,19,26),(17,33,50),(10,13,23),(8,29,37),(1,4,9),
(2,15,17),(4,9,13),(1,9,10),(3,8,11),(15,29,44),(7,9,16),(11,40,51),
(4,9,25),(21,29,50),(5,21,26),(8,23,31),(6,23,29),(2,7,9),(4,5,9),
(1,18,19),(5,14,19),(1,13,14),(7,8,15),(11,23,34),(2,3,5),(2,21,23),
(1,32,33),(1,34,35),(3,16,19),(4,7,11),(9,20,29),(2,17,19),(6,31,37),
(15,16,31),(1,25,26),(1,15,16),(1,24,25),(5,34,39),(7,12,19),(7,20,27)]
rows="""
2 5 13 36 37 41 45 50
3 5 8 14 15 35 37 39 41 42 46 48
4 6 7 14 15 16 18 24 28 38 45
5 8 10 11 13 17 24 32 36 40 46
6 16 19 22 31 33 36 42
7 13 14 17 24 31
8 12 16 22 25 27 42
9 10 14 21 31 32 34
10 16 24 27 39
11 17 26 31 33
12 13 15 18 20 23 26 27 30
13 19 21 22 24 34 36
14 15
15 16 25 31 33 36
16 17 18 19 22 32 33
17 21 23 27 28 29 34 35
18 21
19 25
20 24 25
21 22 27
22 24
23 25 26
24 26
25 27
"""
cert=set()
for line in rows.strip().splitlines():
    i,*js=map(int,line.split())
    cert.update((i,j) for j in js)
assert len(qs)==55 and len(cert)==114
def mask(S): return sum(1<<s for s in S)
E=mask((0,1,51,52)); U=mask(range(2,51))
benchmark=tuple(k for k in range(53) if isqrt(1+24*k)**2==1+24*k)
caps=[0,1,2,3,3,4]+[sum(k<n for k in benchmark) for n in range(6,53)]
def placements(S):
    w=max(S)
    for shape in {tuple(S),tuple(sorted(w-s for s in S))}:
        for d in range(1,52//w+1):
            m=mask(d*s for s in shape)
            for t in range(53-d*w):
                yield m<<t

Q={m for s in qs for m in placements((0,)+s)}
S=set(placements((0,3,9,16,22,25)))
W={}
for n in range(4,53):
    for d in range(1,52//(n-1)+1):
        for a in range(53-(n-1)*d):
            w=mask(range(a,a+n*d,d))
            c=caps[n]-(w&E).bit_count()
            m=w&U
            if c<min(m.bit_count(),9): W[m]=min(c,W.get(m,9))
for m in Q|S:
    m&=U
    W[m]=min(m.bit_count()-1,W.get(m,9))
assert all(c>=0 for c in W.values())
eligible=U
for m,c in W.items():
    if not c: eligible&=~m
reduced={}
for m,c in W.items():
    m&=eligible
    if c<m.bit_count(): reduced[m]=min(c,reduced.get(m,9))
# Each discarded inequality is implied by one retained inequality.
small={}
for m,c in sorted(reduced.items(),key=lambda z:(z[1],-z[0].bit_count(),z[0])):
    if not any(k+(m&~w).bit_count()<=c for w,k in small.items()): small[m]=c

cpp=r'''
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using M=uint64_t;
struct Bound{M m;int c;}; vector<Bound> at[53];
void visit(M prefix,M avail,int left){
    while(__builtin_popcountll(avail)>=left){
        int j=__builtin_ctzll(avail);M m=prefix|(M(1)<<j);avail&=avail-1;
        if(left==1){cout.write(reinterpret_cast<const char*>(&m),sizeof(m));continue;}
        M v=avail;
        for(auto b:at[j])if(__builtin_popcountll(m&b.m)==b.c)v&=~b.m;
        if(__builtin_popcountll(v)>=left-1)visit(m,v,left-1);
    }
}
int main(){
    M U,w; int n,c;cin>>U>>n;
    while(n--){cin>>w>>c;for(M t=w;t;t&=t-1)at[__builtin_ctzll(t)].push_back({w,c});}
    visit(0,U,9);
}
'''
data='\n'.join([f"{eligible} {len(small)}"]+[f"{m} {c}" for m,c in small.items()])+'\n'
with TemporaryDirectory(prefix="sq53small_") as tmp:
    path=Path(tmp)
    (path/"enum.cpp").write_text(cpp)
    run(["g++","-std=c++17","-O3","-march=native",str(path/"enum.cpp"),"-o",str(path/"enum")],check=True)
    raw=run([str(path/"enum")],input=data.encode(),capture_output=True,check=True).stdout
assert len(raw)%8==0
H=[int.from_bytes(raw[h:h+8],"little") for h in range(0,len(raw),8)]
def reflected(m): return mask(52-j for j in range(2,51) if m>>j&1)
assert {reflected(m) for m in H}==set(H)
pairlist=sorted(cert)
clauses={}
multiplicity=Counter()
representatives=[m for m in H if m<=reflected(m)]
for m in representatives:
    members=[j for j in range(2,51) if m>>j&1]
    ps={min((i,j),(52-j,52-i)) for i,j in combinations(members,2)}
    cov=sum(1<<h for h,t in enumerate(pairlist) if t in ps)
    assert cov and len(members)==9
    clauses.setdefault(cov,m)
    multiplicity[cov.bit_count()]+=1
print("Small base certificate:",len(Q),"quartet placements from 55 families;",
      len(S),"placements from one symmetric sextuple;",
      len(small),"nonredundant-by-single-implication scopes.")
print("Residual nine-sets",len(H),"out of",comb(49,9),"reflection orbits",len(representatives),
      "distinct pair-cover clauses",len(clauses),flush=True)
minimal=[]
for c in sorted(clauses,key=lambda v:(v.bit_count(),v)):
    if not any((t&c)==t for t in minimal): minimal.append(c)
print("Inclusion-minimal cover clauses",len(minimal),"size distribution",
      dict(sorted(Counter(c.bit_count() for c in minimal).items())),flush=True)
formula=WCNF()
for c in minimal: formula.append([h+1 for h in range(len(pairlist)) if c>>h&1])
for h in range(len(pairlist)): formula.append([-(h+1)],weight=1)
with RC2(formula) as solver:
    model=solver.compute()
    selected=[h for h in range(len(pairlist)) if h+1 in model]
    assert len(selected)==solver.cost
selmask=sum(1<<h for h in selected)
assert all(c&selmask for c in clauses)
print("Minimum number of endpoint genus-two certificates for this base:",len(selected))
print("Selected canonical pairs:",[pairlist[h] for h in selected])
print("Minimum and maximum selected certificates per reflection orbit:",
      min((c&selmask).bit_count() for c in clauses),max((c&selmask).bit_count() for c in clauses))
print("Coverage completed with no imported research-log sextuples.",
      "Benchmark roots",tuple(isqrt(1+24*k) for k in benchmark))
print("Seconds",round(monotonic()-start,2))
```
