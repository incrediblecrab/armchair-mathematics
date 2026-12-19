```python
from itertools import combinations as C, combinations_with_replacement as CR
from collections import Counter
import networkx as nx
import tempfile, subprocess, shutil
from pathlib import Path

# Case a=19, P=[18]. If a red pair in the six-vertex suffix has
# exactly 12 common red neighbours U in P, the other six rows each
# see at least one of the two columns in blue. At most two of those
# six can start AP4 in P. The remaining >=4 cannot form a blue K4,
# so two of them, y,z, are joined red. Test this necessary projection
# exactly, allowing y,z in arbitrary gaps of U. Neither may start
# AP4 even in U+y+z, and their common red neighbours in U must be a
# blue clique (otherwise P contains a red K4).
#
# Enumerate ALL ordered U, not just the previously supplied seed.
# 37 <= e_blue(U) <= 38, so e_red(U)=28 or 29. A shortest red odd
# cycle exists since alpha(red)<=5. Every outside vertex has <=2
# neighbours on it; their gaps would otherwise give a shorter odd
# cycle or a triangle. Its degree sum is <=24, while 7 cycle
# vertices have degree sum >=35-4. Hence there is an induced C5.
P12=tuple(C(range(12),2))
types=[0]+[1<<i for i in range(5)]+[(1<<i)|(1<<j) for i,j in C(range(5),2)
                                      if j-i not in (1,4)]
types.sort()
images=[{m:sum(1<<((s*i+t)%5) for i in range(5) if m>>i&1) for m in types}
        for s in (-1,1) for t in range(5)]
def indep(A,U,k):
    if k==0: return True
    while U.bit_count()>=k:
        b=U&-U; U^=b
        if indep(A,U&~A[b.bit_length()-1],k-1): return True
    return False

reps={}
for ms in CR(types,7):
    cross=sum(m.bit_count() for m in ms)
    if cross<11 or any(tuple(sorted(g[m] for m in ms))<ms for g in images):
        continue
    A=[0]*12
    def add(i,j):
        A[i]|=1<<j; A[j]|=1<<i
    for i in range(5): add(i,(i+1)%5)
    for i,m in enumerate(ms,5):
        for j in range(5):
            if m>>j&1: add(i,j)
    if max(map(int.bit_count,A))>5: continue
    possible=[(i,j) for i,j in C(range(5,12),2) if not A[i]&A[j]]
    for ned in (28,29):
        need=ned-cross-5
        if need>len(possible): continue
        for es in C(possible,need):
            B=A.copy()
            for i,j in es:
                if B[i]&B[j] or B[i].bit_count()==5 or B[j].bit_count()==5: break
                B[i]|=1<<j; B[j]|=1<<i
            else:
                if indep(B,4095,6): continue
                G=nx.Graph()
                G.add_nodes_from(range(12))
                G.add_edges_from((i,j) for i,j in P12 if B[i]>>j&1)
                sig=(ned,tuple(sorted(v.bit_count() for v in B)))
                bucket=reps.setdefault(sig,[])
                if not any(nx.is_isomorphic(G,F) for F,_ in bucket): bucket.append((G,B))
inputs=[B for sig,bucket in sorted(reps.items()) for _,B in bucket]
print("unordered 12-core representatives",dict(Counter(sum(x.bit_count() for x in B)//2
                                                        for B in inputs)),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using Row=array<int,12>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
int hi(int x){return 31-__builtin_clz((unsigned)x);}
set<Row> cat;
Row R,O,tw;
long long nodes=0;
void orders(int left,int s,int t,int l,Row pred){
    ++nodes;
    if(!left){
        Row b{};
        for(int i=0;i<12;i++) for(int j=0;j<12;j++)
            if(i!=j && !(R[O[i]]>>O[j]&1)) b[i]|=1<<j;
        cat.insert(b);return;
    }
    for(int u=left;u;u&=u-1){
        int v=ix(u),bit=1<<v,rem=left^bit;
        if(tw[v]&left)continue;
        int b=pred[v];
        if((b&(b-1))&t)continue;
        int nt=t,old=b&s;
        if(old)nt|=b&((1<<hi(old))-1);
        Row np=pred;
        for(int w=rem&~R[v];w;w&=w-1)np[ix(w)]|=1<<l;
        O[l]=v;
        orders(rem,s|b,nt,l+1,np);
    }
}
// Test a fully specified order directly by growing the AP2 and AP4
// start sets. Also reject if either marked nonstart enters the AP4 set.
bool ordered(const Row& A,int g,int h,int m,int n){
    int seq[14],p=0;
    for(int i=0;i<=12;i++){
        if(g==i)seq[p++]=12;
        if(h==i)seq[p++]=13;
        if(i<12)seq[p++]=i;
    }
    int s=0,t=0,marked=0;
    for(int j=0;j<14;j++){
        int v=seq[j],b=0;
        if(v>=12)marked|=1<<j;
        for(int i=0;i<j;i++){
            int u=seq[i],x=min(u,v),y=max(u,v);
            bool on=x<12 && (y<12 ? ((A[x]>>y)&1) : (((y==12?m:n)>>x)&1));
            if(on)b|=1<<i;
        }
        if((b&(b-1))&t)return false;
        int old=b&s;
        if(old)t|=b&((1<<hi(old))-1);
        if(t&marked)return false;
        s|=b;
    }
    return true;
}
int main(){
    int N;cin>>N;
    while(N--){
        for(auto& x:R)cin>>x;
        for(int i=0;i<12;i++){
            tw[i]=0;for(int j=0;j<i;j++)
                if(!((R[i]^R[j])&~((1<<i)|(1<<j))))tw[i]|=1<<j;
        }
        orders(4095,0,0,0,Row{});
    }
    cout<<"distinct ordered 12-cores "<<cat.size()<<" order DFS nodes "<<nodes<<endl;
    int by[2]={},surv[2]={},gapcnt[91]={},hist[92]={};
    bool first=true;
    for(const Row& A:cat){
        int e=0;for(int x:A)e+=pc(x);e/=2;by[e-37]++;
        bool clique[4096];clique[0]=true;
        for(int m=1;m<4096;m++){
            int v=ix(m),rem=m&(m-1);
            clique[m]=clique[rem] && !(rem&~A[v]);
        }
        vector<int> allowed[13];
        for(int g=0;g<=12;g++){
            // For an AP6 on U plus one new row the missing blue
            // requirements consist of one or two incident edges.
            // For AP4 starting at the new row there is just one.
            bool bad[4096]={};
            auto add=[&](const vector<int>& path){
                int req=0;
                for(size_t j=1;j<path.size();j++){
                    int u=path[j-1],v=path[j];
                    if(u==12 || v==12)req|=1<<min(u,v);
                    else if(!(A[u]>>v&1))return;
                }
                bad[req]=true;
            };
            for(int m=0;m<4096;m++){
                int k=pc(m);if(k!=5 && k!=3)continue;
                int a[6],n=0;
                for(int i=0;i<=12;i++){
                    if(i==g)a[n++]=12;
                    if(i<12 && (m>>i&1))a[n++]=i;
                }
                if(k==5)add({a[0],a[5],a[1],a[4],a[2],a[3]});
                else if(a[0]==12)add({a[0],a[3],a[1],a[2]});
            }
            for(int i=0;i<12;i++)
                for(int m=0;m<4096;m++)if(m>>i&1)bad[m]|=bad[m^(1<<i)];
            for(int m=0;m<4096;m++)
                if(!bad[m] && pc(m)<=42-e && pc(m)>=7-(42-e))
                    allowed[g].push_back(m);
        }
        int gid=0,num=0;
        for(int g=0;g<=12;g++)for(int h=g;h<=12;h++,gid++){
            bool ok=false;
            for(int m:allowed[g]){
                for(int n:allowed[h]){
                    if(!clique[4095^(m|n)])continue;
                    if(!ordered(A,g,h,m,n))continue;
                    ok=true;
                    if(first){
                        cout<<"first projected witness: U blue adjacency";
                        for(int x:A)cout<<" "<<x;
                        cout<<"; gaps "<<g<<" "<<h<<" blue masks "<<m<<" "<<n<<endl;
                        first=false;
                    }
                    break;
                }
                if(ok)break;
            }
            if(ok){num++;gapcnt[gid]++;}
        }
        hist[num]++;if(num)surv[e-37]++;
    }
    cout<<"cores by blue edges 37,38: "<<by[0]<<" "<<by[1]
        <<"; admitting the required red nonstart pair: "<<surv[0]<<" "<<surv[1]<<endl;
    cout<<"number of feasible ordered gap pairs per core, histogram:";
    for(int i=0;i<92;i++)if(hist[i])cout<<" "<<i<<":"<<hist[i];
    cout<<endl<<"feasible core count for each gap pair (g,h), 0<=g<=h<=12:";
    for(int x:gapcnt)cout<<" "<<x;cout<<endl;
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc,"C++ compiler unavailable"
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"test.cc").write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(p/"test.cc"),"-o",str(p/"test")],check=True)
    data=str(len(inputs))+"\n"+"\n".join(" ".join(map(str,B)) for B in inputs)+"\n"
    subprocess.run([str(p/"test")],input=data,text=True,check=True)
```
