```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Fix the four degree-7 vertices of a red K4, as in turn 7. First find
# unordered completions, then test their orders with the credit deficit.
# The order search uses the inward version: expose columns left to right.
# In a new column the first qualifying row from the bottom earns c2/c4;
# rows can earn r1/r3 only once. Never infer UNSAT from a stopped search.
src = r'''
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
using U=unsigned;
U N[25],all=(1u<<25)-1;
int ord[25],deficit;
unsigned long long nodes,bound;
bool found,stopped;
int pc(U x){return __builtin_popcount(x);}
void go(int j,U left,U r1,U inward,U r3,int losses){
    if(found||stopped)return;
    if(++nodes>bound){stopped=true;return;}
    if(j==25){found=true;return;}
    for(U q=left;q;q&=q-1){
        U b=q&-q;int v=__builtin_ctz(b);
        U s=N[v]&~left,old=s&r1;
        bool t2=false,t4=false,c2=false,c4=false;
        U add3=0,addI=0;
        for(int k=j-1;k>=0;k--){
            U i=1u<<ord[k];if(!(s&i))continue;
            bool t1=(old&i),t3=(inward&i);
            if(t4)goto reject;
            if(t1&&!t2)c2=true;
            if(t1&&t2&&!t3)add3|=i;
            if(t1&&t2&&t3)c4=true;
            if(t2)addI|=i;
            t2|=t1;t4|=t3;
        }
        {
            int L=losses+(j>=2&&!c2)+(j>=4&&!c4);
            if(L>deficit)continue;
            ord[j]=v;
            U rem=left^b,new1=r1|s,new3=r3|add3;
            int missing=L;
            for(int k=0;k<=j;k++){
                U x=1u<<ord[k];
                if(k<24 && !(new1&x) && !(N[ord[k]]&rem))missing++;
                if(k<22 && !(new3&x) && !(N[ord[k]]&rem))missing++;
            }
            if(missing<=deficit)go(j+1,rem,new1,inward|addI,new3,L);
        }
        reject: if(found||stopped)return;
    }
}
int main(int argc,char**argv){
    deficit=atoi(argv[1]);bound=strtoull(argv[2],0,10);
    for(int i=0;i<25;i++)if(scanf("%x",N+i)!=1)return 2;
    go(0,all,0,0,0,0);
    printf("%s %llu",found?"ORDER":stopped?"UNKNOWN":"NO_ORDER",nodes);
    if(found)for(int i:ord)printf(" %d",i);
    puts("");
}
'''
V=range(25)
E=list(combinations(V,2))
P=list(combinations(range(4),2))
ren=[[sum(1<<p[i] for i in range(4) if b>>i&1) for b in range(16)]
     for p in permutations(range(4))]
profiles=[]
for m in (5,6,7):
    for W in combinations_with_replacement([s for s in range(16) if s.bit_count()>=2],m):
        p=tuple(7-sum(s>>i&1 for s in W) for i in range(4))
        if min(p)<2 or max(p)>4 or sum(p)+m!=21:continue
        if W==min(tuple(sorted(tr[b] for b in W)) for tr in ren):profiles.append((W,p))
assert len(profiles)==18

class CNF:
    def __init__(self):
        self.n=1;self.c=[[1]]
    def var(self):
        self.n+=1;return self.n
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s):return
        s.discard(-1);self.c.append(list(s))
    def cap(self,L,k,gate=1):
        a=[l for l in L if abs(l)!=1];k-=L.count(1)
        if k<0:self.add(-gate);return
        if k>=len(a):return
        if not k:
            for v in a:self.add(-gate,-v)
            return
        f=CardEnc.atmost(a,k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=max(self.n,f.nv)
        self.c.extend(c if gate==1 else [-gate,*c] for c in f.clauses)
    def both(self,a,b):
        if a==-1 or b==-1:return -1
        if a==1:return b
        if b==1:return a
        v=self.var();self.c.extend([[-v,a],[-v,b],[v,-a,-b]])
        return v

def build(W,p,e):
    F=CNF();D=2*e-175
    types=[0]*4+[1<<i for i in range(4) for _ in range(p[i])]+list(W)
    # Each P_i together with its own anchor is blue-complete.
    x={}
    for i,j in E:
        if i<4:x[i,j]=1 if types[j]>>i&1 else -1
        elif types[i]==types[j] and types[i].bit_count()==1:x[i,j]=1
        else:x[i,j]=F.var()
    def edge(i,j):return x[min(i,j),max(i,j)]
    inc=[[edge(i,j) for j in V if i!=j] for i in V]
    flags=[[] for i in V]
    for i in range(4,25):
        row=inc[i]
        F.cap([-v for v in row],17) # degree >=7
        F.cap(row,7+D)
        for k in range(1,D+1):
            h=F.var();flags[i].append(h)
            F.cap(row,7+k-1,-h)
            F.cap([-v for v in row],24-7-k,h)
    fs=sum(flags,[])
    F.cap(fs,D);F.cap([-v for v in fs],len(fs)-D)
    # In a common red neighbourhood there is no red triangle. On 13
    # vertices this contradicts the AP6 edge bound. At e=88, even a
    # triangle-free 12-set forces the excluded two-block case (turns 8/9).
    maxcommon=11 if e==88 else 12
    for i,j in E:
        g=x[i,j]
        if g==1:continue
        if i<4 or j<4:
            # At a red pair, common red size = 23-d_i-d_j+common blue.
            # Encode the equivalent upper bound on common BLUE neighbours.
            common=[F.both(edge(i,k),edge(j,k)) for k in V if k!=i and k!=j]
            penalties=[-h for h in flags[i]+flags[j]]
            F.cap(common+penalties,maxcommon-9+len(penalties),-g)
    # Generate only possible red K5s; skip branches with a fixed blue edge.
    def reds(q,can):
        if len(q)==5:
            F.add(*(x[a,b] for a,b in combinations(q,2)));return
        for t,a in enumerate(can):
            if len(q)+len(can)-t<5:break
            reds((*q,a),[b for b in can[t+1:] if x[a,b]!=1])
    reds((),list(V))
    # Lex symmetry inside each identical anchor type: comparing rows
    # after removing the two exchanged positions is a safe lex leader.
    for i in range(4,24):
        j=i+1
        if types[i]!=types[j]:continue
        eq=1
        for k in V:
            if k in (i,j):continue
            a,b=edge(i,k),edge(j,k)
            if a==b:continue
            F.add(-eq,-a,b)
            if abs(a)==abs(b):break
            h=F.var()
            F.add(-eq,-a,-b,h);F.add(-eq,a,b,h)
            eq=h
    return F,x

def unavoidable_cuts(B,x,e):
    # Generate valid cuts from a model, never heuristic exclusions.
    # A red pair with too many common red neighbours is forbidden.
    cuts=[]
    def add(ls):cuts.append(list(dict.fromkeys(l for l in ls if l!=-1)))
    for i,j in E:
        if B[i]>>j&1:continue
        common=[k for k in V if k not in (i,j) and not ((B[i]|B[j])>>k&1)]
        m=12 if e==88 else 13
        if len(common)>=m:
            for Q in (common[:m],common[-m:]):
                add([x[i,j],*(x[min(a,k),max(a,k)] for a in (i,j) for k in Q)])
    def bluecl(q,can):
        if len(q)==6:
            add([-x[i,j] for i,j in combinations(q,2)]);return
        while can.bit_count()+len(q)>=6:
            b=can&-can;can-=b;i=b.bit_length()-1
            bluecl((*q,i),can&B[i])
    bluecl((),(1<<25)-1)
    return cuts

def verify(B,order,e):
    blue={(i,j) for i,j in E if B[order[i]]>>order[j]&1}
    r=sum(all(p not in blue for p in combinations(q,2)) for q in combinations(V,5))
    a=sum(all(p in blue for p in ((i,f),(b,f),(b,h),(c,h),(c,j)))
          for i,b,c,j,h,f in combinations(V,6))
    assert len(blue)==e and (r,a)==(0,0)
    print("verified red mask",hex(sum(1<<k for k,p in enumerate(E) if p not in blue)),
          "budget",e,"hits on 53130 five-sets and 177100 six-sets",r,a,flush=True)

with TemporaryDirectory() as d:
    pth=Path(d)/"order.cpp";exe=Path(d)/"order"
    pth.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(pth),"-o",str(exe)],check=True)
    for e in (90,89,88):
        start=monotonic();stats=Counter();immediate=[];unsat=[];examples=[]
        for ix,(W,p) in enumerate(profiles):
            # For opposite edges of Q the two common red neighbourhoods
            # are disjoint. Both cannot have size 12 (turn 9).
            t={ij:sum(all(b>>i&1 for i in ij) for b in W) for ij in P}
            if (max(t.values())>(2 if e==88 else 3) or
                any(t[i,j]==t[tuple(k for k in range(4) if k not in (i,j))]==3 for i,j in P)):
                immediate.append(ix);continue
            F,x=build(W,p,e)
            with Solver(name='cadical195',bootstrap_with=F.c) as s:
                stop=start+min(84,(ix+1)*6)
                while monotonic()<stop:
                    s.conf_budget(3000);ans=s.solve_limited()
                    if ans is None:continue
                    if not ans:
                        unsat.append(ix);break
                    pos=set(s.get_model())
                    B=[sum(1<<j for j in V if j!=i and x[min(i,j),max(i,j)] in pos) for i in V]
                    assert min(v.bit_count() for v in B)==7 and sum(v.bit_count() for v in B)==2*e
                    cuts=unavoidable_cuts(B,x,e)
                    if cuts:
                        stats['lazy-cut models']+=1
                        for c in cuts:s.add_clause(c)
                        continue
                    out=subprocess.check_output([str(exe),str(90-e),"4000000"],
                        input=" ".join(format(v,"x") for v in B),text=True).split()
                    stats[out[0]]+=1
                    if out[0]=="ORDER":
                        verify(B,list(map(int,out[2:])),e)
                        raise SystemExit
                    if out[0]=="UNKNOWN":
                        if len(examples)<2:examples.append((ix,[hex(v) for v in B]))
                        break
                    s.add_clause([-v if v in pos else v for v in x.values() if abs(v)>1])
        print("budget",e,"degree-seven anchor profiles, lexicographic generation order:",
              "immediate exclusions",immediate,"solver exclusions (unchecked)",unsat,
              "counts",dict(stats),"seconds",round(monotonic()-start,1),
              "first ordering timeouts",examples,flush=True)
```
