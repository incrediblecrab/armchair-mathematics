```python
import time, itertools, tempfile, subprocess, shutil
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx

# Close the e(U)=6 layer. A surviving graph may be assumed to have no C5
# containing adjacent full-degree vertices and having total deficit <=3:
# turn 3 reconstructed those graphs and turn 4 closed their new targets.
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
int h[6],e,adjU[64],sz[64],a[6],f[64],v[12],b[12],X[64],one[6],cap[6];
int lo,hi,K,opt[64],cost[64],lim[64],no,un[65],gain[65][8],pmax[6];
int hullP[8]={1,1,1,2,1,2,3,1},hullD[8]={0,1,2,1,3,3,2,5};
vector<int>I,M;
struct Perm{int p[6],q[64];};vector<Perm> grp;
long long tickn=0,na=0,ncan=0,nleaf=0,nstruct=0,remaining=0;
map<pair<int,int>,long long>hist;
set<string>seen;
Clock::time_point deadline;
void tick(){if((++tickn&32767)==0&&Clock::now()>deadline)throw 1;}
int pc(unsigned x){return __builtin_popcount(x);}
int ct(unsigned x){return __builtin_ctz(x);}
bool canon(){
    for(auto &g:grp){
        int i=0;
        while(i<6 && a[i]==a[g.p[i]])++i;
        if(i<6){if(a[i]<a[g.p[i]])return false;continue;}
        for(int s:I)if(f[s]!=f[g.q[s]]){
            if(f[s]<f[g.q[s]])return false;break;
        }
    }
    return true;
}
bool aug(int j,int alive,int &vis,int *mate){
    int z=alive&~X[b[j]]&~vis;
    while(z){int i=ct(z);vis|=1<<i;
        if(mate[i]<0||aug(mate[i],alive,vis,mate)){mate[i]=j;return true;}
        z&=~vis;
    }
    return false;
}
bool hall(){
    for(int s:I){
        int as=4095&~X[s],bs=0;
        for(int j=0;j<12;++j)if(!(s&b[j]))bs|=1<<j;
        int k=pc(as)+pc(bs)+sz[s]-12;
        if(k>min(pc(as),pc(bs)))return false;
        int mate[12];fill(mate,mate+12,-1);
        while(bs&&k>0){int j=ct(bs);bs&=bs-1;int vis=0;k-=aug(j,as,vis,mate);}
        if(k>0)return false;
    }
    return true;
}
void finish(int n,int E){
    ++nleaf;fill(b+n,b+12,0);
    unsigned G[30]={};int def[30];
    auto add=[&](int i,int j){G[i]|=1u<<j;G[j]|=1u<<i;};
    for(int i=0;i<6;++i)for(int z=h[i];z;z&=z-1)if(ct(z)<i)add(i,ct(z));
    for(int i=0;i<12;++i){
        for(int z=v[i];z;z&=z-1)add(ct(z),i+6);
        for(int z=b[i];z;z&=z-1)add(ct(z),i+18);
        for(int j=0;j<12;++j)if(!(v[i]&b[j]))add(i+6,j+18);
    }
    int check=0;
    for(int i=0;i<30;++i){
        def[i]=12-pc(G[i]);check+=pc(G[i]);if(def[i]<0)return;
        for(int j=0;j<i;++j){
            if(G[i]>>j&1){if(G[i]&G[j])abort();}
            else if(!(G[i]&G[j]))return;
        }
    }
    if(check!=2*E)abort();
    if(!hall())return;
    ++nstruct;
    // Search all full anchor edges, not just the one used to reconstruct G.
    // Each outside u has neighbours on both sides by saturation. Choosing
    // the cheapest neighbour on each side gives exactly the cheapest C5
    // using u and that anchor edge.
    for(int i=0;i<30;++i)if(!def[i])for(unsigned z=G[i];z;z&=z-1){
        int j=ct(z);if(j>=i||def[j])continue;
        unsigned U=((1u<<30)-1)&~(G[i]|G[j]);
        for(unsigned r=U;r;r&=r-1){
            int u=ct(r);if(def[u]>=4)continue;
            int x=13,y=13;
            for(unsigned l=G[u]&G[i];l;l&=l-1)x=min(x,def[ct(l)]);
            for(unsigned l=G[u]&G[j];l;l&=l-1)y=min(y,def[ct(l)]);
            if(x+y+def[u]<=3)return;
        }
        int twice=0;for(unsigned r=U;r;r&=r-1)twice+=pc(U&G[ct(r)]);
        if(twice>12)return; // dense U already covered
    }
    vector<int> reps,w;
    for(int i=0;i<30;++i){
        int j=0;while(j<(int)reps.size()&&G[i]!=G[reps[j]])++j;
        if(j==(int)w.size()){w.push_back(0);reps.push_back(i);}++w[j];
    }
    int t=w.size();++hist[{E,t}];
    if(E==171&&t<12)return;
    ++remaining;string s;
    for(int k:w)s+=to_string(k)+",";
    s+=" ";for(int i=0;i<t;++i)for(int j=0;j<i;++j)s+=char('0'+((G[reps[i]]>>reps[j])&1));
    if(seen.insert(s).second)cout<<"G "<<E<<" "<<s<<"\n";
}
void genB(int j,int n,int tb,int missing,int budget,int ta){
    tick();
    if((missing&~un[j])||pc(missing)>(12-n)*6)return;
    int left=12-n;
    if(tb<ta)for(int l=0;l<8;++l)
        if(hullP[l]*(ta-tb)>left*gain[j][l]+hullD[l]*budget)return;
    if(j==no||!left){if(!missing&&tb>=ta)finish(n,171+budget);return;}
    genB(j+1,n,tb,missing,budget,ta);
    int m=opt[j],c=cost[j],k=min(left,lim[j]);if(c)k=min(k,budget/c);
    for(int z=m;z;z&=z-1)k=min(k,cap[ct(z)]);
    int old[6];copy(cap,cap+6,old);
    for(int z=m;z;z&=z-1){
        int u=ct(z);
        // Here cap is an upper bound on the additional number of B-neighbours.
        // If this mask occurs then min deficit on the B side is <= c.
        // delta(u) must be >=4-c-pmax[u].
        int used=0;for(int l=0;l<n;++l)used+=(b[l]>>u)&1;
        cap[u]=min(cap[u],12-pc(h[u])-a[u]-used-max(0,4-c-pmax[u]));
        k=min(k,cap[u]);
    }
    for(int f=1;f<=k;++f){
        b[n+f-1]=m;for(int z=m;z;z&=z-1)--cap[ct(z)];
        genB(j+1,n+f,tb+f*sz[m],missing&~m,budget-f*c,ta);
    }
    copy(old,old+6,cap);
}
void side(int n,int ta){
    ++na;for(int x:a)if(!x)return;
    f[0]=12-n;if(!canon())return;
    fill(v+n,v+12,0);fill(one,one+6,0);
    for(int i=0;i<n;++i)for(int z=v[i];z;z&=z-1)one[ct(z)]|=1<<i;
    for(int s=1;s<64;++s)X[s]=X[s&(s-1)]|one[ct(s)];
    for(int s:I)if(pc(X[s])<sz[s])return;
    ++ncan;K=ta+e-27;
    for(int i=0;i<6;++i){
        cap[i]=12-pc(h[i])-a[i];
        pmax[i]=(18-K)/a[i];
    }
    no=0;
    for(int m:M){
        int c=pc(X[m])-sz[m];if(c>K)continue;
        bool ok=true;
        for(int u=0;u<6;++u)if(!((m|adjU[m])>>u&1)&&!(one[u]&~X[m]))ok=false;
        if(!ok)continue;
        int k=11;
        for(int s:I)if(!(s&m))k=min(k,12-sz[s]-pc(X[m]&~X[s]));
        for(int z=m;z;z&=z-1){
            int u=ct(z);k=min(k,cap[u]-max(0,4-pmax[u]-c));
        }
        if(k>0){opt[no]=m;cost[no]=c;lim[no++]=k;}
    }
    un[no]=0;fill(gain[no],gain[no]+8,0);
    for(int j=no-1;j>=0;--j){
        un[j]=un[j+1]|opt[j];
        for(int l=0;l<8;++l)gain[j][l]=max(gain[j+1][l],hullP[l]*sz[opt[j]]-hullD[l]*cost[j]);
    }
    b[0]=0;genB(0,1,0,63,K,ta);
}
void genA(int j,int n,int ta){
    tick();if(j==(int)M.size()||n==11){if(ta>=lo)side(n,ta);return;}
    int m=M[j],p=sz[m];if(ta+(11-n)*p<lo)return;
    int k=min(11-n,(hi-ta)/p);
    for(int z=m;z;z&=z-1){int u=ct(z);k=min(k,11-pc(h[u])-a[u]);}
    genA(j+1,n,ta);
    for(int i=1;i<=k;++i){
        v[n+i-1]=m;f[m]=i;for(int z=m;z;z&=z-1)++a[ct(z)];
        genA(j+1,n+i,ta+i*p);
    }
    f[m]=0;for(int z=m;z;z&=z-1)a[ct(z)]-=k;
}
int main(int argc,char**argv){
    int code=stoi(argv[1]),ms=stoi(argv[2]),j=0;
    for(int i=0;i<6;++i)for(int k=0;k<i;++k,++j)if(code>>j&1){
        h[i]|=1<<k;h[k]|=1<<i;++e;
    }
    for(int s=0;s<64;++s){
        sz[s]=pc(s);for(int z=s;z;z&=z-1)adjU[s]|=h[ct(z)];
        if(!(adjU[s]&s)){I.push_back(s);if(s)M.push_back(s);}
    }
    sort(M.begin(),M.end(),[](int a,int b){return sz[a]!=sz[b]?sz[a]>sz[b]:a<b;});
    array<int,6> p={0,1,2,3,4,5};
    while(next_permutation(p.begin(),p.end())){
        Perm g;copy(p.begin(),p.end(),g.p);g.q[0]=0;
        for(int s=1;s<64;++s)g.q[s]=g.q[s&(s-1)]|(1<<p[ct(s)]);
        bool ok=true;for(int i=0;i<6;++i)if(g.q[h[i]]!=h[p[i]])ok=false;
        if(ok)grp.push_back(g);
    }
    lo=27-e;hi=36-e;deadline=Clock::now()+chrono::milliseconds(ms);
    bool done=true;try{genA(0,0,0);}catch(int){done=false;}
    cout<<(done?"DONE ":"PARTIAL ")<<code<<" "<<na<<" "<<ncan<<" "<<nleaf<<" "<<nstruct<<" "<<remaining<<"\n";
    for(auto [k,v]:hist)cout<<"H "<<k.first<<" "<<k.second<<" "<<v<<"\n";
}
"""
def instances(e):
    for g in nx.graph_atlas_g():
        if len(g)==6 and g.number_of_edges()==e and not any(nx.triangles(g).values()):
            code=sum(int(g.has_edge(i,j))<<(i*(i-1)//2+j) for i in g for j in range(i))
            inds=sum(not any(g.has_edge(i,j) for i,j in itertools.combinations(s,2))
                     for k in range(7) for s in itertools.combinations(g,k))
            yield inds,code

with tempfile.TemporaryDirectory() as td:
    path=Path(td);cpp=path/"a.cpp";exe=path/"a";cpp.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(cpp),"-o",str(exe)],check=True)
    jobs=sorted(instances(6))
    print("e(U)=6 jobs (number of independent masks, graph code):",jobs,flush=True)
    end=time.monotonic()+253
    bucket=defaultdict(list);summary=Counter()
    def run(code,ms):
        out=subprocess.check_output([str(exe),str(code),str(ms)],text=True)
        for l in out.splitlines():
            if not l.startswith("G "):
                print(l,flush=True);continue
            _,E,ww,bb=l.split();w=tuple(map(int,ww.rstrip(",").split(",")))
            g=nx.Graph();g.add_nodes_from((i,{"w":v}) for i,v in enumerate(w))
            g.add_edges_from((i,j) for i in g for j in range(i) if bb[i*(i-1)//2+j]=="1")
            E=int(E);assert sum(w)==30 and sum(w[i]*w[j] for i,j in g.edges)==E
            key=E,tuple(sorted((w[i],sum(w[j] for j in g[i])) for i in g))
            if any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["w"]==b["w"]) for h in bucket[key]):continue
            bucket[key].append(g);summary[E,len(w)]+=1
            print("REMAINING",code,E,ww,bb,flush=True)
    for i,(_,code) in enumerate(jobs):
        run(code,max(50,int(1000*(end-time.monotonic())/(len(jobs)-i))))
    extra=sorted(instances(5))
    for i,(_,code) in enumerate(extra):
        if time.monotonic()>end-1:break
        print("e(U)=5:",code,flush=True)
        run(code,max(100,int(1000*(end-time.monotonic())/(len(extra)-i))))
    print("Distinct new order targets:",sorted(summary.items()),flush=True)
```
