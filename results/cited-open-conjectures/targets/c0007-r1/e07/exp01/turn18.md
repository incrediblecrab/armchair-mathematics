```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from time import monotonic
import shutil, subprocess, tempfile
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Resolve the 58-edge, degree-five 18-vertex neighbourhood bottleneck in
# its ACTUAL order. By turn 17 it consists of one of the 301 ordered
# triangle-free T, a red pair x,y, and four other vertices D. The six
# outside vertices are blue-complete except xy. D misses all T.
# The seven hits of x,y are disjoint, missing a blue K5 in T. Insert
# x,y in their true relative order; insert the indistinguishable D one
# at a time. Never use reversal as a symmetry. Also test 59..62 when
# an actual 25-vertex placement forces a separated red pair of anchors:
# compute the full 18-vertex, 58-edge classification first, with no
# anchor assumption or 25-vertex deficit.
start=monotonic()
E=tuple(combinations(range(12),2))
P=IDPool()
B={e:P.id() for e in E}
C=[[B[e] for e in combinations(q,2)] for q in combinations(range(12),3)]
for a,h,c,d,e,j in combinations(range(12),6):
    C.append([-B[a,j],-B[h,j],-B[h,e],-B[c,e],-B[c,d]])
for ls,k in ((list(B.values()),38),([-x for x in B.values()],29)):
    C.extend(CardEnc.atmost(ls,k,vpool=P,encoding=EncType.seqcounter).clauses)
W=[]
with Solver(name='g4',bootstrap_with=C) as s:
    while s.solve():
        pos=set(s.get_model())
        adj=[sum(1<<j for j in range(12) if j!=i and B[min(i,j),max(i,j)] in pos)
             for i in range(12)]
        W.append(adj)
        s.add_clause([-x if x in pos else x for x in B.values()])
assert len(W)==301
words=[a for a in W if sum(x.bit_count() for x in a)==74]
assert len(words)==30

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int B[18],ordr[18],sample[18],sa[18],Tadj[12];
long long stages[5],candidates=0,zeros=0;
long long byfirst[19]={},byp[19]={};
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
bool safe(int n){
    int seen=0,late=0,starts=0,pre[18]={};
    for(int h=0;h<n;h++){
        int v=ordr[h],z=B[v]&seen;
        for(int s=z&starts;s;s&=s-1)if(z&pre[ix(s)])return false;
        int add=0;
        for(int s=z&late;s;s&=s-1)add|=pre[ix(s)];
        starts|=z&add;late|=z;pre[v]=seen;seen|=1<<v;
    }
    return true;
}
void insertD(int n,int first){
    if(n==18){
        int ft=19,p=0;
        for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)
            if(!(B[ordr[a]]>>ordr[b]&1))for(int c=b+1;c<18;c++)
                if(!(B[ordr[a]]>>ordr[c]&1)&&!(B[ordr[b]]>>ordr[c]&1)){
                    ft=min(ft,c+1);p=max(p,a+1);
                }
        byfirst[ft]++;byp[p]++;
        if(stages[4]==1){copy(ordr,ordr+18,sample);copy(B,B+18,sa);}
        return;
    }
    for(int at=first;at<=n;at++){
        for(int j=n;j>at;j--)ordr[j]=ordr[j-1];ordr[at]=n;
        if(safe(n+1)){stages[n-13]++;insertD(n+1,at+1);}
        for(int j=at;j<n;j++)ordr[j]=ordr[j+1];
    }
}
int main(){
    int nw;cin>>nw;
    for(int w=0;w<nw;w++){
        for(int &a:Tadj)cin>>a;
        for(int k=0;k<4096;k++)if(pc(k)==5){
            bool cl=true;
            for(int z=k;z;z&=z-1){int i=ix(z);if((Tadj[i]&k)!=(k^(1<<i)))cl=false;}
            if(!cl)continue;
            int both=4095^k;
            for(int x=both;x;x=(x-1)&both){
                int y=both^x;
                if(pc(x)>5||pc(y)>5)continue;
                candidates++;
                copy(Tadj,Tadj+12,B);B[12]=x;B[13]=y;
                for(int i=0;i<12;i++){
                    if(x>>i&1)B[i]|=1<<12;
                    if(y>>i&1)B[i]|=1<<13;
                }
                for(int i=14;i<18;i++){
                    B[i]=((63<<12)^(1<<i));
                    B[12]|=1<<i;B[13]|=1<<i;
                }
                for(int i=0;i<14;i++)for(int j=i+1;j<14;j++){
                    for(int t=0,next=0;t<14;t++)ordr[t]=t==i?12:t==j?13:next++;
                    if(safe(14)){stages[0]++;insertD(14,0);}
                }
            }
        }
    }
    cout<<"ordered T/row candidates "<<candidates<<"; safe insertions through 0..4 twins:";
    for(auto x:stages)cout<<" "<<x;cout<<"\n";
    for(int i=1;i<=18;i++)if(byfirst[i])cout<<"first triangle "<<i<<" "<<byfirst[i]<<"\n";
    for(int i=1;i<=18;i++)if(byp[i])cout<<"maximal-p triangle "<<i<<" "<<byp[i]<<"\n";
    if(stages[4]){
        cout<<"BLUE";for(int i=0;i<18;i++){
            int y=0;for(int j=0;j<18;j++)if(sa[sample[i]]>>sample[j]&1)y|=1<<j;
            cout<<" "<<y;
        }cout<<"\n";
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td)
    (d/'q.cpp').write_text(src)
    cc=shutil.which('g++') or shutil.which('clang++')
    assert cc
    subprocess.run([cc,'-O3','-std=c++17',str(d/'q.cpp'),'-o',str(d/'q')],check=True)
    data=str(len(words))+'\n'+'\n'.join(' '.join(map(str,w)) for w in words)
    out=subprocess.run([str(d/'q')],input=data,text=True,capture_output=True,check=True,
                       timeout=max(1,210-(monotonic()-start))).stdout
print(out,flush=True)
for line in out.splitlines():
    if line.startswith("BLUE "):
        a=list(map(int,line.split()[1:]))
        es=list(combinations(range(18),2))
        blue={e for e in es if a[e[0]]>>e[1]&1}
        k=sum(all(e not in blue for e in combinations(q,2)) for q in combinations(range(18),4))
        h=sum({(i,f),(j,f),(j,e),(c,e),(c,d)}<=blue
              for i,j,c,d,e,f in combinations(range(18),6))
        assert k==h==0 and len(blue)==58
        print("18-neighbourhood ONLY; red mask, blue count, red K4, blue AP6",
              hex(sum(1<<i for i,e in enumerate(es) if e not in blue)),len(blue),k,h,flush=True)

# For minimum degree six in an 18-vertex 58-edge neighbourhood R, a
# degree-six vertex v leaves A of size six and T'=N_R(v) of size 11.
# Propagate *all* its local types at once using the degree histogram.
# A red pair with a 12-vertex common neighbourhood in the global graph
# is not assumed to be present in this alternative.
from math import comb
import networkx as nx
def leq(n,k):
    if k==0:yield ();return
    for z in range(n+1):
        for a in leq(n-z,k-1):yield (z,)+a
def prof(m):
    # For A, x_i=deg_red_A(i)+y_i with d_blue_global(i)=6+y_i.
    # In R there are 2m-108 units of degree surplus over six.
    result=[]
    V=tuple(range(6))
    for idx,g in enumerate(nx.graph_atlas_g()):
        if len(g)!=6:continue
        h=g.number_of_edges()
        if h>m-50:continue
        if any(all(not g.has_edge(*e) for e in combinations(q,2))
               for q in combinations(V,5)):continue
        red=[]
        for k in range(1,5):
            for q in combinations(V,k):
                if all(g.has_edge(*e) for e in combinations(q,2)):
                    red.append((q,sum(all(g.has_edge(i,j) for i in q) for j in V)))
        if any(len(q)==4 for q,c in red):continue
        deg=tuple(g.degree(i) for i in V)
        for y in leq(min(m-50-h,2*m-108),6):
            x=tuple(a+b for a,b in zip(deg,y)); e=m-21-h-sum(y)
            if not 29<=e<=34 or any(z+e>38 for z in x):continue
            if any(sum(x[i] for i in q)<11+c-(0,12,5,0)[len(q)] for q,c in red):continue
            if any(z>m-47-6 for z in y):continue
            # If T'+a is triangle-free, it has at least 37 edges.
            # When x_a<6, a has >=6 red neighbours in T', so T'+a
            # cannot be triangle-free. This does not exclude a itself.
            result.append((idx,tuple(sorted(y)),e))
    return sorted(set(result))
def histograms(m,profiles):
    ans=[]
    for h in combinations_with_replacement(range(m-52),18):
        # This fallback is not used: enumerate partitions of the
        # small surplus directly below.
        break
    def partitions(left,lo,n):
        if left==0:yield ();return
        if n==0:return
        for z in range(lo,min(left,m-53)+1):
            for w in partitions(left-z,z,n-1):yield (z,)+w
    for part in partitions(2*m-108,1,18):
        H=Counter((0,)*(18-len(part))+part)
        usable=[y for _,y,_ in profiles if not (Counter(y)- (H-Counter([0])))]
        if not usable:continue
        # For each surplus z>0 the total number of its incidences to
        # low vertices is between H[z]*max(0,6+z-(#high-1)) and
        # H[z]*min(6+z,#low). Solve this integer aggregate exactly.
        distinct=sorted(set(usable))
        p=IDPool(); C=[]
        pick=[[p.id() for _ in distinct] for i in range(H[0])]
        def atmost(ls,k):
            if k<0:C.append([]);return
            if k<len(ls):C.extend(CardEnc.atmost(ls,k,vpool=p,encoding=EncType.seqcounter).clauses)
        for row in pick:C.append(row);atmost(row,1)
        for i in range(len(pick)-1):
            for j in range(len(distinct)):
                C.append([-pick[i][j],*pick[i+1][j:]])
        for z,nz in H.items():
            if z==0:continue
            a=[v for row in pick for y,v in zip(distinct,row) for _ in range(y.count(z))]
            lb=nz*max(0,6+z-(len(part)-1));ub=nz*min(6+z,H[0])
            atmost(a,ub);atmost([-v for v in a],len(a)-lb)
        with Solver(name='g4',bootstrap_with=C) as s:
            if s.solve():ans.append(part)
    return ans
from itertools import combinations_with_replacement
for m in (58,59):
    ps=prof(m)
    print("minimum-six local types (atlas ID, sorted surpluses in A, e(T'))",
          m,"number",len(ps),"first",ps[:8],flush=True)
    hist=histograms(m,ps)
    print("compatible positive-surplus degree histograms",m,len(hist),hist,flush=True)
```
