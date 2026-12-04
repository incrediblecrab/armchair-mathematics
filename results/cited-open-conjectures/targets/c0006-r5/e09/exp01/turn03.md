```python
from pathlib import Path
import itertools as it
import shutil, subprocess, tempfile, time
from collections import Counter, defaultdict
import networkx as nx

work = Path("ord413_kaqn29hx")
if not (work / "order.cpp").is_file():
    work = Path(tempfile.mkdtemp(prefix="ord413_cycle_", dir="."))
work = work.resolve()
print("Workspace:", work, flush=True)

# Choose u in the six-vertex remainder U, a in A adjacent to u, and
# b in B adjacent to u. The two full anchors and b,u,a form a red C5.
# Enumerate anchor-mask tables grouped by the deficit d of this C5.
# A vertex outside the cycle sees at most two cycle vertices. Consequently
# d = sum_C(12-degree) = (# seeing one) + 2*(# seeing none).
#
# In cyclic indexing, T_i consists of vertices seeing cycle vertices i-1,i+1.
# Two regular vertices in consecutive classes can have a common neighbour
# only among the exceptional vertices. Thus disjoint exception masks force
# exactly the red edges between consecutive classes, by saturation.
src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
int m,d,h[4],lab[4],w[5],anchor[5],F,base,blockedLimit,orderC[5],sel[5];
int deg[4],offsetC[5],offsetZ,endSlot[6][4],nodesizes[30];
unsigned G[30];
struct Table{int f[8]={}, hit[8]={},vals[8]={},nv=0,inc[4]={},sum=0;};
vector<Table> tab[5];
vector<int> opt[5];
map<pair<int,int>,long long> hist;
set<string> emitted;
long long visits=0,leaves=0,passed=0;
Clock::time_point deadline;
int pc(unsigned z){return __builtin_popcount(z);}
int bit(unsigned z){return __builtin_ctz(z);}
void tick(){if((++visits&65535)==0&&Clock::now()>deadline)throw 1;}
bool adjc(int i,int j){return (i+1)%5==j||(j+1)%5==i;}
void make(int i,int k,int left,Table &a){
    if(k==(int)opt[i].size()){
        if(left)return;
        Table b=a;
        for(int s=0;s<(1<<m);++s)if(b.f[s]){
            b.vals[b.nv++]=s;b.sum+=pc(s)*b.f[s];
            for(int p=0;p<m;++p)if(s>>p&1)b.inc[p]+=b.f[s];
            for(int z=0;z<(1<<m);++z)if(s&z)b.hit[z]+=b.f[s];
        }
        tab[i].push_back(b);return;
    }
    int s=opt[i][k],old=a.f[s];
    for(int f=(k+1==(int)opt[i].size()?left:0);f<=left;++f){
        a.f[s]=old+f;make(i,k+1,left-f,a);
    }
    a.f[s]=old;
}
bool augment(int j,unsigned alive,unsigned &seen,int *mate){
    unsigned z=G[j]&alive&~seen;
    while(z){
        int i=bit(z);seen|=1u<<i;
        if(mate[i]<0||augment(mate[i],alive,seen,mate)){mate[i]=j;return true;}
        z&=~seen;
    }
    return false;
}
bool alphaOK(unsigned A,unsigned B,unsigned U){
    for(unsigned s=U;;s=(s-1)&U){
        unsigned ns=0;
        for(unsigned z=s;z;z&=z-1)ns|=G[bit(z)];
        if(!(s&ns)){
            unsigned a=A&~ns,b=B&~ns;
            int k=pc(s)+pc(a)+pc(b)-12;
            if(k>min(pc(a),pc(b)))return false;
            if(k>0){
                int mate[30];fill(mate,mate+30,-1);
                for(;b&&k;b&=b-1){unsigned seen=0;if(augment(bit(b),a,seen,mate))--k;}
                if(k)return false;
            }
        }
        if(!s)break;
    }
    return true;
}
void finish(int E){
    ++leaves;fill(G,G+30,0);
    int typ[30],msk[30],p=0;
    for(int i=0;i<5;++i){
        auto &a=tab[i][sel[i]];
        offsetC[i]=p;typ[p]=i;msk[p++]=anchor[i];
        for(int z=0;z<a.nv;++z){
            int s=a.vals[z];
            for(int k=0;k<a.f[s]-(s==anchor[i]);++k){typ[p]=i;msk[p++]=s;}
        }
    }
    offsetZ=p;
    auto join=[&](int i,int j){G[i]|=1u<<j;G[j]|=1u<<i;};
    for(int i=0;i<p;++i){
        for(int j=0;j<i;++j)
            if(adjc(typ[i],typ[j])&&!(msk[i]&msk[j]))join(i,j);
        for(int j=0;j<m;++j)if(msk[i]>>j&1)join(i,p+j);
    }
    for(int i=0;i<m;++i)for(int j=0;j<i;++j)if(h[i]>>j&1)join(p+i,p+j);
    unsigned A=G[offsetC[0]],B=G[offsetC[1]],U=((1u<<30)-1)&~(A|B);
    if(p+m!=30||pc(A)!=12||pc(B)!=12||(A&B)||pc(U)!=6)abort();
    int check=0;
    for(int i=0;i<30;++i){
        check+=pc(G[i]);if(pc(G[i])>12)return;
        for(int j=0;j<i;++j){
            bool edge=G[i]>>j&1,shared=G[i]&G[j];
            if(edge&&shared)abort();
            if(!edge&&!shared)return;
        }
    }
    if(check!=2*E)abort();
    for(unsigned x=A;x;x&=x-1)for(unsigned y=B;y;y&=y-1){
        int i=bit(x),j=bit(y);
        if(bool(G[i]>>j&1)==bool(G[i]&G[j]&U))abort();
    }
    if(!alphaOK(A,B,U))return;
    ++passed;
    vector<int> r,weights;
    for(int i=0;i<30;++i){
        int j=0;while(j<(int)r.size()&&G[i]!=G[r[j]])++j;
        if(j==(int)r.size()){r.push_back(i);weights.push_back(0);}
        ++weights[j];
    }
    int t=r.size();++hist[{E,t}];
    if(E==171&&t<12)return;
    string s;
    for(int v:weights)s+=to_string(v)+",";
    s+=" ";
    for(int i=0;i<t;++i)for(int j=0;j<i;++j)s+=char('0'+((G[r[i]]>>r[j])&1));
    if(emitted.insert(s).second)cout<<"G "<<E<<" "<<s<<"\n";
}
void search(int k,int lost,int incid){
    tick();
    if(k==5){
        int E=base+F+incid-lost;
        if(E>=171)finish(E);
        return;
    }
    int i=orderC[k];
    for(int j=0;j<(int)tab[i].size();++j){
        tick();auto &a=tab[i][j];
        bool ok=true;int remCap=0;
        for(int z=0;z<m;++z){
            if(deg[z]+a.inc[z]>12){ok=false;break;}
            remCap+=min(12-deg[z]-a.inc[z],endSlot[k+1][z]);
        }
        if(!ok)continue;
        int b=lost;
        for(int v=0;v<k&&b<=blockedLimit;++v)if(adjc(i,orderC[v])){
            auto &o=tab[orderC[v]][sel[orderC[v]]];
            for(int l=0;l<a.nv;++l)b+=a.f[a.vals[l]]*o.hit[a.vals[l]];
        }
        if(b>blockedLimit||base+F+incid+a.sum+remCap-b<171)continue;
        sel[i]=j;
        for(int z=0;z<m;++z)deg[z]+=a.inc[z];
        search(k+1,b,incid+a.sum);
        for(int z=0;z<m;++z)deg[z]-=a.inc[z];
    }
}
int main(int argc,char**argv){
    int id,ms=stoi(argv[1]);
    deadline=Clock::now()+chrono::milliseconds(ms);
    while(cin>>id>>d>>m){
        for(int i=0;i<5;++i)cin>>w[i];
        for(int z=0;z<m;++z)cin>>lab[z];
        int f;cin>>f;F=pc(f);fill(h,h+4,0);
        for(int i=0;i<m;++i)for(int j=0;j<i;++j)if(f>>(i*(i-1)/2+j)&1){
            h[i]|=1<<j;h[j]|=1<<i;
        }
        base=0;bool possible=true;
        for(int i=0;i<5;++i){
            base+=w[i]*w[(i+1)%5];tab[i].clear();opt[i].clear();
            int forbid=0,anch=0;
            for(int z=0;z<m;++z){
                if(lab[z]==i)anch|=1<<z;
                if(lab[z]>=0&&adjc(lab[z],i))forbid|=1<<z;
            }
            anchor[i]=anch;
            for(int s=0;s<(1<<m);++s)if(!(s&forbid)){
                int nh=0;
                for(int z=0;z<m;++z)if(s>>z&1)nh|=h[z];
                if((nh&s)||(anch&~(s|nh)))continue;
                opt[i].push_back(s);
            }
            Table a;a.f[anch]=1;make(i,0,w[i]-1,a);
            if(tab[i].empty())possible=false;
        }
        blockedLimit=base+12*m-F-171;
        // T3 belongs to U. Then choose the tables determining A=N(0),
        // before the two remaining regular classes belonging to B=N(1).
        int ord[5]={3,1,4,0,2};
        if(tab[1].size()>tab[4].size())swap(ord[1],ord[2]);
        if(tab[0].size()>tab[2].size())swap(ord[3],ord[4]);
        copy(ord,ord+5,orderC);
        for(int z=0;z<m;++z){
            deg[z]=pc(h[z]);endSlot[5][z]=0;
            for(int k=4;k>=0;--k){
                int a=0;
                for(auto &t:tab[ord[k]])a=max(a,t.inc[z]);
                endSlot[k][z]=endSlot[k+1][z]+a;
            }
        }
        try{if(possible&&blockedLimit>=0)search(0,0,0);}
        catch(int){cout<<"PARTIAL "<<id<<"\n";break;}
        cout<<"DONE "<<id<<"\n";
    }
    cout<<"TOTAL "<<visits<<" "<<leaves<<" "<<passed<<"\n";
    for(auto [k,v]:hist)cout<<"H "<<k.first<<" "<<k.second<<" "<<v<<"\n";
}
"""
(work/"cyc.cpp").write_text(src)
exe=work/"cyc"
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                str(work/"cyc.cpp"),"-o",str(exe)],check=True)

def profiles(maxd):
    seen=set()
    for d in range(maxd+1):
        for m in range((d+1)//2,d+1):
            zero=d-m
            for singles in it.combinations_with_replacement(range(5), m-zero):
                lab=(-1,)*zero+singles
                for a in range(d+1):
                    for b in range(d-a+1):
                        deficit=(0,0,a,b,d-a-b)
                        y=[12-deficit[i]-lab.count(i) for i in range(5)]
                        twice=[y[i]+y[(i-1)%5]+y[(i+1)%5]-y[(i-2)%5]-y[(i+2)%5]
                               for i in range(5)]
                        if any(v<2 or v%2 for v in twice): continue
                        w=tuple(v//2 for v in twice)
                        assert sum(w)+m==30
                        transforms=[]
                        for sgn in (1,-1):
                            for shift in range(5):
                                p=[(sgn*i+shift)%5 for i in range(5)]
                                if deficit[p.index(0)] or deficit[p.index(1)]: continue
                                ww=tuple(w[p.index(i)] for i in range(5))
                                for q in it.permutations(range(m)):
                                    ll=tuple(p[lab[i]] if lab[i]>=0 else -1 for i in q)
                                    if ll==tuple(sorted(ll)): transforms.append((ww,ll,q))
                        for f in range(1<<(m*(m-1)//2)):
                            def edge(i,j):
                                i,j=max(i,j),min(i,j)
                                return i!=j and (f>>(i*(i-1)//2+j)&1)
                            if any(edge(i,j) and lab[i]==lab[j]>=0
                                   for i,j in it.combinations(range(m),2)):continue
                            if any(edge(i,j) and edge(j,k) and edge(i,k)
                                   for i,j,k in it.combinations(range(m),3)):continue
                            key=min((ww,ll,sum(int(edge(q[i],q[j]))<<(i*(i-1)//2+j)
                                    for i in range(m) for j in range(i))) for ww,ll,q in transforms)
                            if key in seen:continue
                            seen.add(key)
                            yield (d,m,*w,*lab,f)

jobs=list(profiles(3))
print("Profiles by (cycle deficit, exceptions):",sorted(Counter(x[:2] for x in jobs).items()),flush=True)
lines=[f"{i} "+" ".join(map(str,x))+"\n" for i,x in enumerate(jobs)]
(work/"cyc_jobs.in").write_text("".join(lines))
out=work/"cyc_out.txt"
with out.open("w") as f:
    subprocess.run([str(exe),"220000"],input="".join(lines),text=True,stdout=f,check=True)
raw=out.read_text().splitlines()
done={int(line.split()[1]) for line in raw if line.startswith("DONE ")}
print("Completed profiles:",sorted(Counter(jobs[i][:2] for i in done).items()),flush=True)
for line in raw:
    if line.startswith(("TOTAL ","PARTIAL ","H ")): print(line)
bucket=defaultdict(list)
examples=[]
for line in raw:
    if not line.startswith("G "):continue
    _,E,ww,bb=line.split()
    E=int(E);w=list(map(int,ww.rstrip(",").split(",")))
    g=nx.Graph()
    g.add_nodes_from((i,{"w":v}) for i,v in enumerate(w))
    g.add_edges_from((i,j) for i in g for j in range(i) if bb[i*(i-1)//2+j]=="1")
    sig=(E,tuple(sorted((w[i],sum(w[j] for j in g[i])) for i in g)))
    if any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["w"]==b["w"]) for h in bucket[sig]):continue
    bucket[sig].append(g);examples.append((E,len(w),ww,bb))
print("Distinct remaining target graphs E/classes:",sorted(Counter(x[:2] for x in examples).items()))
print("Examples:",examples[:4])
(work/"cyc_targets.in").write_text("".join(
    f"{t} 13 {ww.rstrip(',').replace(',',' ')} {bb}\n" for E,t,ww,bb in examples))
```
