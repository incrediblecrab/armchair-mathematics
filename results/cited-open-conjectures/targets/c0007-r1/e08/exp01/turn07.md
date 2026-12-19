```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Use the credit search on smaller induced subgraphs that EVERY degree-7
# branch must contain. At budget e there are at most 2e-175 vertices of
# degree >7. At least 20 vertices thus have degree exactly 7, and among
# them there is a red K4 Q by the supplied 19-vertex bound.
#
# Each outsider must see Q in blue. Private neighbours P_i of q_i form
# a blue clique together with q_i (the other three anchors are red to
# all of them). The remaining W has 5..7 vertices by counting the 28
# blue incidences. For each pair i,j the induced graph on
# {q_i,q_j} + P_i + P_j + W_ij is red-triangle-free, where W_ij has
# blue anchor neighbourhood EXACTLY {i,j}. Catalogue its possible
# edge counts by a descending-column search, not an unordered relaxation.
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <utility>
using namespace std;
using U=unsigned;
int n,loE,hiE;
U all,red[13],Mslots,Dslots;
unsigned long long leaves,nodes,byE[80];
map<array<int,3>, set<array<int,4>>> tab;
inline int pc(U x){return __builtin_popcount(x);}
inline int id(U x){return __builtin_ctz(x);}
inline U low(int j){return (1u<<j)-1;}
int cross(U a,U b){
    int e=0;
    for(;a;a&=a-1)e+=pc(b&~red[id(a)]);
    return e;
}
void record(int E){
    ++leaves;++byE[E];
    for(int i=0;i<n;i++)for(U s=red[i]&~low(i+1);s;s&=s-1){
        int j=id(s);
        U p=red[j]&~(1u<<i),q=red[i]&~(1u<<j);
        U w=all&~(p|q|(1u<<i)|(1u<<j));
        int a=pc(p),b=pc(q),c=pc(w);
        // From the private-clique bound and sum p>=14, each p_i is 2..4.
        if(a<2||a>4||b<2||b>4)continue;
        int k=cross(p,q),l=cross(p,w),r=cross(q,w);
        int h=(cross(w,w)-c)/2;
        if(a>b){swap(a,b);swap(l,r);}
        tab[{a,b,c}].insert({k,l,r,h});
        if(a==b)tab[{a,b,c}].insert({k,r,l,h});
    }
}
void dfs(int j,U marked,U blocked,U paidD,int E){
    ++nodes;
    if(j==0){if(E>=loE)record(E);return;}
    U rows=low(j),Z=blocked&rows;
    // In a red-triangle-free colouring at most one blocked row is live.
    // Its strict right interval is blue-complete, hence size <=5.
    if(pc(Z)>1||(Z && j-id(Z)>5))return;
    if(E>hiE)return;
    int capacity=j+max(0,min(j,n-2)-1)+pc(rows&Mslots&~marked)
                   +pc(rows&Dslots&~(blocked|paidD));
    if(E+capacity<loE)return;
    U mayR=0;
    for(int i=0;i<j;i++)
        if(!(red[i]&red[j]) && pc(red[i])<5)mayR|=1u<<i;
    if(Z&~mayR)return;
    U freeR=mayR&~Z;
    int room=5-pc(red[j])-pc(Z);
    if(room<0)return;
    for(U sub=freeR;;sub=(sub-1)&freeR){
        if(pc(sub)<=room){
            U R=Z|sub,S=rows&~R,old=S&marked;
            U above=old ? S&~low(id(old)+1) : 0;
            U mark=S?(S&(S-1)):0;
            U oldj=red[j];red[j]|=R;
            for(U x=R;x;x&=x-1)red[id(x)]|=1u<<j;
            dfs(j-1,marked|mark,blocked|above,paidD|(above&marked),E+pc(S));
            for(U x=R;x;x&=x-1)red[id(x)]^=1u<<j;
            red[j]=oldj;
        }
        if(!sub)break;
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);all=low(n);loE=(n*(n-6)+1)/2;hiE=4*n-10;
    Mslots=low(n-1)&~1u;Dslots=low(n-2)&~3u;
    dfs(n-1,0,0,0,0);
    printf("N %d %llu %llu",n,nodes,leaves);
    for(int i=0;i<=hiE;i++)if(byE[i])printf(" %d:%llu",i,byE[i]);
    puts("");
    for(auto &entry:tab){
        auto [a,b,c]=entry.first;
        for(auto v:entry.second)printf("%d %d %d %d %d %d %d\n",
            a,b,c,v[0],v[1],v[2],v[3]);
    }
}
'''
tabs=defaultdict(set)
complete=set()
with TemporaryDirectory() as d:
    code=Path(d)/"local.cpp"
    exe=Path(d)/"local"
    code.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(code),"-o",str(exe)],check=True)
    for n in (12,11,10,9,8,7,6):
        try:
            text=subprocess.check_output([str(exe),str(n)],text=True,timeout=32)
        except subprocess.TimeoutExpired:
            print("local n",n,"INCOMPLETE; using no exclusions from it",flush=True)
            continue
        lines=text.splitlines()
        print("n, DFS nodes, ordered avoiders, e:count",lines[0],flush=True)
        complete.add(n)
        for line in lines[1:]:
            a,b,c,k,l,r,h=map(int,line.split())
            tabs[a,b,c].add((k,l,r,h))
            tabs[b,a,c].add((k,r,l,h))

# Independent exhaustive check of the projection on six vertices,
# including the roles of the ordered AP6 and the distinguished red pair.
E=list(combinations(range(6),2))
check=defaultdict(set)
valid=0
for mask in range(1<<15):
    R={p for bit,p in enumerate(E) if mask>>bit&1}
    if not R.intersection({(0,5),(1,5),(1,4),(2,4),(2,3)}):continue
    if any(all(p in R for p in combinations(t,2)) for t in combinations(range(6),3)):continue
    valid+=1
    def blue(i,j):return tuple(sorted((i,j))) not in R
    for i,j in R:
        p=[x for x in range(6) if x not in (i,j) and not blue(x,j)]
        q=[x for x in range(6) if x not in (i,j) and not blue(x,i)]
        w=set(range(6))-{i,j}-set(p)-set(q)
        if min(len(p),len(q))<2:continue
        k=sum(blue(x,y) for x in p for y in q)
        l=sum(blue(x,y) for x in p for y in w)
        r=sum(blue(x,y) for x in q for y in w)
        h=sum(blue(x,y) for x,y in combinations(w,2))
        check[len(p),len(q),len(w)].add((k,l,r,h))
        check[len(q),len(p),len(w)].add((k,r,l,h))
assert dict(check)=={key:z for key,z in tabs.items() if sum(key)+2==6}
print("direct six-vertex red-triangle/AP6 avoiders:",valid,flush=True)

# Enumerate anchor types up to permutations of the four distinguished
# vertices. Verify the complete coverage via all ordered type multisets.
pairs=list(combinations(range(4),2))
types=[b for b in range(16) if b.bit_count()>=2]
perms=list(permutations(range(4)))
rename=[[sum(1<<pi[k] for k in range(4) if b>>k&1) for b in range(16)] for pi in perms]
profiles={}
for m in (5,6,7):
    for W in combinations_with_replacement(types,m):
        p=tuple(7-sum(b>>i&1 for b in W) for i in range(4))
        if min(p)<2 or max(p)>4 or sum(p)+m!=21:continue
        canon=min(tuple(sorted(tr[b] for b in W)) for tr in rename)
        if W==canon:profiles[W]=p
print("unlabelled degree-seven-anchor profiles by |W|:",
      dict(Counter(map(len,profiles))),flush=True)

# For each local table entry, count its contribution to total degrees of
# the private and connector classes. For any nonnegative integral weights
# on those classes, summing the six independent minima gives a rigorous
# lower bound; a vertex of degree >7 consumes the shared excess 2e-175.
# Pair graphs overlap only in a baseline blue clique, counted separately.
# For connector vertices include the uncharged edges they still REQUIRE:
# the bound below tests weighted degree upper limits, so omitting those
# edges relaxes, never strengthens, an exclusion.
summ=Counter()
survivors={}
for budget in (90,89,88):
    stat=Counter()
    for W,p in profiles.items():
        local=[]
        bad=False
        for i,j in pairs:
            c=W.count(1<<i|1<<j)
            n=2+p[i]+p[j]+c
            if n>12:
                bad=True;break
            opts=tabs[p[i],p[j],c] if n in complete else {(0,0,0,0)}
            if not opts:
                bad=True;break
            local.append((i,j,opts))
        if bad:
            stat["no local graph"]+=1;continue
        # The fifth weight is shared by W. The small weight grid is a
        # relaxation, not a purported complete compatibility test.
        from itertools import product
        for wt in product(range(3),repeat=5):
            if max(wt)==0:continue
            base=sum(wt[i]*p[i]**2 for i in range(4))
            base+=wt[4]*sum(b.bit_count() for b in W)
            lower=base+sum(min((wt[i]+wt[j])*k+(wt[i]+wt[4])*l+
                               (wt[j]+wt[4])*r+2*wt[4]*h for k,l,r,h in opts)
                           for i,j,opts in local)
            cap=7*(sum(p[i]*wt[i] for i in range(4))+len(W)*wt[4])
            if lower>cap+(2*budget-175)*max(wt):
                bad=True;break
        if bad:stat["incompatible degree counts"]+=1
        else:
            stat["survive local test"]+=1
            survivors.setdefault(budget,[]).append((W,p))
    print("25-vertex budget",budget,"minimum degree 7:",dict(stat),flush=True)
    if survivors.get(budget):
        print("first unresolved (connector masks, private counts):",survivors[budget][0],flush=True)
```
