```python
from itertools import combinations as C, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from pysat.solvers import Solver

start = monotonic()
E = list(C(range(12), 2))
idx = {p:i+1 for i,p in enumerate(E)}
F = [[idx[a,b],idx[a,c],idx[b,c]] for a,b,c in C(range(12),3)]
F += [[-idx[a,f],-idx[b,f],-idx[b,e],-idx[c,e],-idx[c,d]]
      for a,b,c,d,e,f in C(range(12),6)]
cores = []
with Solver(name="g4", bootstrap_with=F) as g:
    while g.solve():
        m = g.get_model()[:66]
        cores.append(sum(1<<j for j,v in enumerate(m) if v>0))
        g.add_clause([-v for v in m])
cores.sort(key=lambda h:(h.bit_count(),h))
assert Counter(h.bit_count() for h in cores)=={37:30,38:271}

# Generalize the named branch: allow EVERY red graph on the five blue
# neighbours of an internal degree-five root, not just a red star.
# On T+root+five neighbours, a red wing edge xy requires T outside
# N_B(x) union N_B(y) to be a blue clique; a red wing triangle must
# cover T. Together with no red K4 within the wing these are exact.
P5 = list(C(range(5),2))
Pidx = {p:i for i,p in enumerate(P5)}
seen = set()
shapes = []
for r in range(1,1024):
    if r in seen:
        continue
    orbit = {sum(1<<Pidx[tuple(sorted((p[i],p[j])))] for k,(i,j) in enumerate(P5) if r>>k&1)
             for p in permutations(range(5))}
    seen.update(orbit)
    if any(all(r>>Pidx[e]&1 for e in C(S,2)) for S in C(range(5),4)):
        continue
    # Assign the most constrained vertex first; choose a connected prefix
    # wherever possible. This relabelling does not restrict orders.
    def score(p):
        return tuple((sum(r>>Pidx[tuple(sorted((p[i],p[j])))]&1 for j in range(i)),
                      sum(r>>k&1 for k,e in enumerate(P5) if p[i] in e)) for i in range(5))
    p = max(permutations(range(5)), key=score)
    rr = sum(1<<k for k,(i,j) in enumerate(P5) if r>>Pidx[tuple(sorted((p[i],p[j])))]&1)
    shapes.append(rr)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,18>;
int pc[4096],below[4096],SHP[64],ns;
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
int wt(int x){return __builtin_popcount((unsigned)x);}
void edge(Row& B,int i,int j){B[i]|=1<<j;B[j]|=1<<i;}
bool step(int S,int D,int H,int& d,int& h){
    if((S&(S-1))&H)return false;
    int x=S&D;
    d=D|S;h=H|(x?(S&((1<<(31-__builtin_clz((unsigned)x)))-1)):0);
    return true;
}
struct Order{
    const Row &B;
    const int *gap;
    int n,seq[18]{},tw[6]{},nt=0,rem=0,earlier[18]{},nb[18]{},nb2[18]{},result[18]{};
    Order(const Row& b,const int* g,int n):B(b),gap(g),n(n){
        int all=(1<<n)-1;
        for(int v=12;v<n;v++){
            int closed=(B[v]|1<<v)&all;
            if(closed==((B[12]|1<<12)&all))tw[nt++]=v;
            else{
                rem|=1<<v;
                for(int j=13;j<v;j++)if(closed==((B[j]|1<<j)&all))earlier[v]|=1<<j;
            }
        }
    }
    void toggle(int* a,int v,int p){
        for(int z=B[v]&((1<<n)-1);z;z^=lo(z))a[ix(z)]^=1<<p;
    }
    bool merge(int p,int m,int t,int D,int H){
        if(p==m&&t==nt)return true;
        for(int mode=0;mode<2;mode++){
            if(mode==0?t==nt:p==m)continue;
            int v=mode==0?tw[t]:seq[p],d,h;
            if(!step(nb2[v],D,H,d,h))continue;
            result[p+t]=v;toggle(nb2,v,p+t);
            bool ok=merge(p+(mode==1),m,t+(mode==0),d,h);
            toggle(nb2,v,p+t);if(ok)return true;
        }
        return false;
    }
    bool dfs(int p,int r,int m,int D,int H){
        if(p==12&&!r)return merge(0,m,0,0,0);
        int domain=p<12?1<<p:0;
        for(int z=r;z;z^=lo(z)){
            int v=ix(z),a=gap[B[v]&4095]>>p;
            if(!a)return false;
            if((a&1)&&!(earlier[v]&r))domain|=1<<v;
        }
        for(int z=domain;z;z^=lo(z)){
            int v=ix(z),d,h;
            if(!step(nb[v],D,H,d,h))continue;
            seq[m]=v;toggle(nb,v,m);
            bool ok=dfs(p+(v<12),r&~(1<<v),m+1,d,h);
            toggle(nb,v,m);if(ok)return true;
        }
        return false;
    }
    bool run(){return dfs(0,rem,0,0,0);}
};
struct Stats{long long leaf=0,minimal=0,orderable=0,marked=0;};
map<array<int,3>,Stats> stats;
map<array<int,8>,int> signature;
set<array<int,3>> sample;
struct Search{
    Row T{};
    int e,cl[4096]{},gap[4096]{},mincover[4096]{},R[5]{},mask[5]{},shape,base,coreID;
    vector<int> allowed,partner[4096];
    int twin[5]{};
    void init(){
        e=0;for(int z:T)e+=wt(z);e/=2;cl[0]=1;
        for(int s=1;s<4096;s++){int b=lo(s);cl[s]=cl[s^b]&&!((s^b)&~T[ix(b)]);}
        int pat[5][2]={{0,5},{1,5},{1,4},{2,4},{2,3}};
        for(int g=0;g<=12;g++){
            bool forbid[4096]{};
            for(int s=0;s<4096;s++)if(pc[s]==5){
                int a[6],n=0;
                for(int z=s;z;z^=lo(z)){int v=ix(z);a[n++]=v+(v>=g);}
                a[5]=g;sort(a,a+6);
                int req=0;bool good=true;
                for(auto& p:pat){
                    int x=a[p[0]],y=a[p[1]];
                    if(x==g)req|=1<<(y-1);
                    else if(y==g)req|=1<<x;
                    else if(!(T[x-(x>g)]&(1<<(y-(y>g))))){good=false;break;}
                }
                if(good)forbid[req]=true;
            }
            for(int b=1;b<4096;b*=2)for(int s=0;s<4096;s++)if(s&b)forbid[s]|=forbid[s^b];
            for(int s=0;s<4096;s++)if(!forbid[s])gap[s]|=1<<g;
        }
        for(int s=0;s<4096;s++)if(gap[s])allowed.push_back(s);
        sort(allowed.begin(),allowed.end(),[](int a,int b){return pc[a]!=pc[b]?pc[a]<pc[b]:a<b;});
        for(int a:allowed){
            mincover[a]=99;
            for(int b:allowed)if(cl[4095&~(a|b)]){
                partner[a].push_back(b);mincover[a]=min(mincover[a],pc[b]);
            }
        }
    }
    bool private_edge(int i,int h){
        int m=mask[i]^h;
        for(int j=0;j<5;j++)if(R[i]>>j&1){
            if(!cl[4095&~(m|mask[j])])return true;
            for(int k=0;k<j;k++)if((R[i]&R[j])>>k&1)
                if((m|mask[j]|mask[k])!=4095)return true;
        }
        return false;
    }
    void leaf(int sum){
        int cost=base+sum;
        auto& st=stats[{e,cost,shape}];st.leaf++;
        // Keep only attachments minimal AFTER freezing the two core anchor
        // positions. A nonprivate attachment edge must then end at one of
        // those positions. Reject no case on grounds of global minimality.
        int forcedmarks=0;
        for(int i=0;i<5;i++)for(int z=mask[i];z;z^=lo(z))
            if(!private_edge(i,lo(z)))forcedmarks|=lo(z);
        if(pc[forcedmarks]>2)return;
        vector<array<int,8>> marks;
        for(int i=0;i<12;i++)for(int j=0;j<12;j++)if(i!=j&&!(T[i]&(1<<j))){
            if(forcedmarks&~((1<<i)|(1<<j)))continue;
            int q=pc[T[i]&T[j]],a=pc[T[i]]-q,b=pc[T[j]]-q;
            if(a>4||b>4||a<2||b<2)continue;
            int count[4]{},sing=0;
            for(int k=0;k<5;k++){
                int t=((mask[k]>>i)&1)+2*((mask[k]>>j)&1);
                count[t]++;if(!t)sing|=1<<k;
            }
            if(count[0]<2||count[0]>4)continue;
            bool ok=true;
            for(int z=sing;z;z^=lo(z))if(R[ix(z)]&sing)ok=false;
            if(ok)marks.push_back({a,b,q,count[0],count[1],count[2],count[3],e});
        }
        if(marks.empty())return;
        st.minimal++;
        Row B=T;
        for(int i=0;i<5;i++){
            edge(B,12,13+i);
            for(int j=0;j<i;j++)if(!(R[i]>>j&1))edge(B,13+i,13+j);
            for(int z=mask[i];z;z^=lo(z))edge(B,13+i,ix(z));
        }
        Order o(B,gap,18);
        if(!o.run())return;
        st.orderable++;st.marked+=marks.size();
        for(auto k:marks){
            auto it=signature.find(k);
            if(it==signature.end()||cost<it->second)signature[k]=cost;
        }
        if(sample.insert({e,cost,shape}).second){
            // Check the emitted order against the original subgraph definitions.
            int k4=0,ap=0;
            for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)
            for(int c=b+1;c<18;c++)for(int d=c+1;d<18;d++){
                int v[4]={a,b,c,d};bool red=true;
                for(int t=0;t<4;t++)for(int u=0;u<t;u++)if(B[v[t]]&(1<<v[u]))red=false;
                k4+=red;
                for(int e=d+1;e<18;e++)for(int f=e+1;f<18;f++){
                    int* s=o.result;
                    auto blue=[&](int i,int j){return (B[s[i]]>>s[j])&1;};
                    ap+=blue(a,f)&&blue(b,f)&&blue(b,e)&&blue(c,e)&&blue(c,d);
                }
            }
            assert(k4==0&&ap==0);
            cout<<"verified wing example eT/cost/red5mask/coreID "<<e<<" "<<cost<<" "<<shape<<" "<<coreID<<" masks";
            for(int x:mask)cout<<" "<<x;cout<<" order";for(int v:o.result)cout<<" "<<v;cout<<endl;
        }
    }
    void gen(int k,int sum){
        if(k==5){leaf(sum);return;}
        int lb[5]{},fixedlb=0;
        for(int i=k;i<5;i++){
            for(int j=0;j<k;j++)if(R[i]>>j&1)lb[i]=max(lb[i],mincover[mask[j]]);
            fixedlb+=lb[i];
        }
        // Every still-unassigned red pair needs at least seven T neighbours
        // counting multiplicity: an uncovered blue clique has size <=5.
        int best=fixedlb;
        for(int i=k;i<5;i++)for(int j=k;j<i;j++)if(R[i]>>j&1)
            best=max(best,fixedlb+max(0,7-lb[i]-lb[j]));
        if(base+sum+best>59)return;
        const vector<int>* L=&allowed;
        for(int j=0;j<k;j++)if((R[k]>>j&1)&&partner[mask[j]].size()<L->size())L=&partner[mask[j]];
        for(int h:*L){
            if(base+sum+pc[h]+fixedlb-lb[k]>59)break;
            if(twin[k]>=0&&h<mask[twin[k]])continue;
            bool ok=true;
            for(int j=0;j<k&&ok;j++)if(R[k]>>j&1){
                if(!cl[4095&~(h|mask[j])])ok=false;
                for(int i=0;i<j;i++)if((R[k]&R[j])>>i&1)
                    if((h|mask[j]|mask[i])!=4095)ok=false;
            }
            if(ok){mask[k]=h;gen(k+1,sum+pc[h]);}
        }
    }
    void run(){
        init();
        for(int t=0;t<ns;t++){
            shape=SHP[t];fill(R,R+5,0);
            int k=0;
            for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,k++)if(shape>>k&1){R[i]|=1<<j;R[j]|=1<<i;}
            for(int i=0;i<5;i++){
                twin[i]=-1;for(int j=0;j<i;j++)if(!((R[i]^R[j])&~((1<<i)|(1<<j))))twin[i]=j;
            }
            base=e+15-wt(shape);gen(0,0);
        }
    }
};
int main(){
    for(int s=1;s<4096;s++)pc[s]=pc[s^lo(s)]+1;
    cin>>ns;for(int i=0;i<ns;i++)cin>>SHP[i];
    auto start=chrono::steady_clock::now();int done=0;
    for(int id=0;id<301;id++){
        Search g;g.coreID=id;for(int i=0;i<12;i++)cin>>g.T[i];g.run();done++;
        if(id==29||id==300||chrono::duration<double>(chrono::steady_clock::now()-start).count()>215){
            cout<<"completed whole ordered cores "<<done<<"/301"<<endl;
            if(id!=29)break;
        }
    }
    map<pair<int,int>,Stats> total;
    for(auto& [key,v]:stats){
        auto &w=total[{key[0],key[1]}];
        w.leaf+=v.leaf;w.minimal+=v.minimal;w.orderable+=v.orderable;w.marked+=v.marked;
        if(v.orderable)cout<<"surviving red5 shape eT/cost/mask/orderable "<<key[0]<<" "<<key[1]<<" "<<key[2]<<" "<<v.orderable<<"\n";
    }
    for(auto& [key,v]:total)cout<<"total eT/cost/attachments/marked-minimal/orderable/root-marks "
        <<key.first<<" "<<key.second<<" "<<v.leaf<<" "<<v.minimal<<" "<<v.orderable<<" "<<v.marked<<"\n";
    for(auto& [k,c]:signature){
        cout<<"SIG";for(int v:k)cout<<" "<<v;cout<<" "<<c<<"\n";
    }
}
'''
data = [str(len(shapes)), " ".join(map(str,shapes))]
for h in cores:
    row = [0]*12
    for t,(i,j) in enumerate(E):
        if h>>t&1:
            row[i] |= 1<<j
            row[j] |= 1<<i
    data.append(" ".join(map(str,row)))
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"wings")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=src,text=True,check=True)
    res = subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,timeout=277,check=True)
sig = {}
for line in res.stdout.splitlines():
    if line.startswith("SIG "):
        *k,c = map(int,line.split()[1:])
        sig[tuple(k)]=c
    else:
        print(line)
print("distinct orderable marked support signatures by eT and least wing cost",
      sorted(Counter((k[-1],c) for k,c in sig.items()).items()))
print("signature format: two T singleton counts, double count, wing support counts 00/01/10/11, eT -> minimum")
print(sorted(sig.items()))
print("elapsed", round(monotonic()-start,2))
```
