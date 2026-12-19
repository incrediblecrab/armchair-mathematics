```python
from pathlib import Path
from collections import Counter
import hashlib, subprocess, time
import numpy as np

work = Path("/home/runner/work/_temp/w/heavy13-myjeajce")
assert work.is_dir()
profiles = [(r,p,q,l,h) for r,p,q in [(0,4,9),(0,5,8),(0,6,7),(1,5,7),(1,6,6)]
            for l in range(3-r,13-3*r-q) for h in range(q+4*r+l,13+r)]
assert len(profiles) == 14
def stem(z): return "_".join(map(str,z))
for z in profiles:
    r,p,q,l,h = z
    A = np.load(work/f"r{r}p{p}q{q}h{h}.npz")["rows"]
    # Group representatives by heavy-degree signature for cut-domain reuse.
    # Row index in the .npz remains the externally visible orbit identifier.
    out = []
    for idx, row in enumerate(A.tolist()):
        col = [sum(x>>j&1 for x in row) for j in range(p+r)]
        H = sorted(range(p),key=col.__getitem__) + list(range(p,p+r))
        T = sorted(range(q),key=lambda j:row[j].bit_count()) + list(range(q,q+r))
        sig = tuple(col[j] for j in H) + tuple(row[t].bit_count() for t in T)
        adj = tuple(sum((row[t]>>j&1)<<i for i,j in enumerate(H)) for t in T)
        out.append((sig,idx,adj))
    out.sort()
    (work/(stem(z)+".in")).write_text("".join(
        f"{idx} "+" ".join(map(str,adj))+"\n" for _,idx,adj in out))
    print(z, "signatures",len(set(s for s,_,_ in out)), "orbits",len(out),flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int N=13,FULL=8191;
int pc[8192],r,p,q,l,h,P,Q,C,T,slackH,slackT,loH[N],loT[N],upH[N],upT[N],hd[N],td[N];
int O[N],I[N],edgeid[N][N];
struct Cut {uint16_t x,y;};
struct Edge {int u,v;vector<Cut> d;};
vector<Edge> edges;
vector<Cut> basecuts;
vector<int> lastkey;
int bit(int x){return 1<<x;}
int low(int x){return x&-x;}
int which(int x){return __builtin_ctz(x);}
int dec(int a,int b){return max(0,a-b);}
int cornermax(int k,int available,int excluded){return min(k,available-excluded);}
bool makebase(){
    basecuts.clear();
    int needH=0,needT=0;
    for(int i=0;i<N;i++){
        loH[i]=(C&bit(i))?dec(4,hd[i]):0;
        loT[i]=(T&bit(i))?dec(4,td[i]):0;
        needH+=loH[i];needT+=loT[i];
    }
    slackH=3*p-l-needH;slackT=3*q-l-needT;
    if(min(slackH,slackT)<0)return false;
    for(int i=0;i<N;i++){
        upH[i]=min(p-int(bool(P&bit(i))),loH[i]+slackH);
        upT[i]=min(q-int(bool(Q&bit(i))),loT[i]+slackT);
        if(loH[i]>upH[i]||loT[i]>upT[i])return false;
    }
    int ml=l-(3-r)+1; // a light matching of size 3-r is necessary
    for(int a=0;a<N;a++)for(int b=0;b<a;b++){
        int S=bit(a)|bit(b), V=FULL^S;
        for(int X=(V-1)&V;X;X=(X-1)&V){
            int Y=V^X;
            if(min(pc[X],pc[Y])<2 || !(X&T) || !(Y&C))continue;
            int px=pc[P&X], qy=pc[Q&Y],ca=pc[C&~Y],ta=pc[T&~X];
            int qa=q-qy,pa=p-px;
            // P_X needs light arcs to Q\Y, while Q_Y needs light arcs
            // from P\X. No arc can contribute to both demands.
            int da=dec(3,ca-1),db=dec(3,ta-1);
            if((px&&da>ml)||(qy&&db>ml))continue;
            int al=px*da,bl=qy*db;
            if(al+bl>l)continue;
            int cyneed=0,txneed=0,axcap=0,bycap=0;
            bool ok=true;
            for(int i=0;i<N&&ok;i++){
                int k=bit(i);
                if(C&k){
                    if(Y&k){
                        cyneed+=loH[i];
                        if(loH[i]>pa-int(bool(P&k)))ok=false;
                    }else axcap+=cornermax(upH[i],px,int(bool(P&X&k)));
                }
                if(T&k){
                    if(X&k){
                        txneed+=loT[i];
                        if(loT[i]>qa-int(bool(Q&k)))ok=false;
                    }else bycap+=cornermax(upT[i],qy,int(bool(Q&Y&k)));
                }
            }
            if(!ok)continue;
            al=max(al,3*px-axcap);bl=max(bl,3*qy-bycap);
            if(al+bl>l || al+txneed>3*qa || bl+cyneed>3*pa)continue;
            basecuts.push_back({(uint16_t)X,(uint16_t)Y});
        }
    }
    return true;
}
uint16_t outunion[8192],twice[8192],inunion[8192];
void domains(){
    vector<int> key;
    for(int i=0;i<N;i++){key.push_back(pc[I[i]]);key.push_back(pc[O[i]]);}
    if(key!=lastkey){
        lastkey=key;
        for(int i=0;i<N;i++){hd[i]=pc[I[i]];td[i]=pc[O[i]];}
        makebase();
    }
    if(basecuts.empty())return;
    for(int x=1;x<=FULL;x++){
        int b=low(x),v=which(b),z=x^b;
        outunion[x]=outunion[z]|O[v]; twice[x]=twice[z]|(outunion[z]&O[v]);
        inunion[x]=inunion[z]|I[v];
    }
    for(auto c:basecuts){
        int X=c.x,Y=c.y,J=Y&outunion[X];
        if(!J || (J&(J-1)) || (J&twice[X]))continue;
        int v=which(J),B=I[v]&X,u=which(B),S=FULL^(X|Y);
        assert(pc[B]==1);
        // Full allowed adjacency upper bound on the two required neighborhoods.
        // Into a high head, only P tails or actual heavy arcs are possible;
        // out of a high tail, only Q heads or actual heavy arcs are possible.
        if(!(X&P) && ((S|B)&C&~outunion[X^B]))continue;
        if(!(Y&Q) && ((S|J)&T&~inunion[Y^J]))continue;
        // If only light tails remain in X-u (resp. only light heads in Y-v),
        // every required Q target (resp. P source) uses a distinct light arc.
        // These two collections of required arcs may share an arc; test separately.
        if(!((X^B)&T) && pc[(S|B)&Q]>min(l,pc[X^B]*(l-2+r)))continue;
        if(!((Y^J)&C) && pc[(S|J)&P]>min(l,pc[Y^J]*(l-2+r)))continue;
        edges[edgeid[u][v]].d.push_back(c);
    }
}
#ifndef LIBONLY
int main(int argc,char**argv){
    assert(argc==8);
    r=atoi(argv[1]);p=atoi(argv[2]);q=atoi(argv[3]);l=atoi(argv[4]);h=atoi(argv[5]);
    P=bit(p)-1;Q=(bit(q)-1)<<p;C=FULL^Q;T=FULL^P;
    for(int i=0;i<=FULL;i++)pc[i]=__builtin_popcount(i);
    ifstream in(argv[6]); int nlines=atoi(argv[7]),idx,rows[10];
    long long n=0,empty=0,nd=0,nb=0,largest=0;
    while(in>>idx){
        for(int i=0;i<q+r;i++)in>>rows[i];
        if(nlines>0 && idx%nlines)continue;
        memset(O,0,sizeof O);memset(I,0,sizeof I);edges.clear();
        for(int t=0;t<q+r;t++){
            int u=p+t;
            for(int j=0;j<p+r;j++)if(rows[t]&bit(j)){
                int v=j<p?j:N-1;
                assert(u!=v);
                I[v]|=bit(u);O[u]|=bit(v);
                edgeid[u][v]=edges.size();edges.push_back({u,v,{}});
            }
        }
        assert((int)edges.size()==h);domains();
        bool no=false;for(auto &e:edges){
            no|=e.d.empty(); nd+=e.d.size(); largest=max(largest,(long long)e.d.size());
        }
        n++;empty+=no;nb+=basecuts.size();
    }
    cout<<"sample "<<n<<" individual-empty "<<empty<<" base-cuts "<<nb<<" witness-domain-sum "<<nd
        <<" largest-domain "<<largest<<"\n";
}
#endif
'''
(work/"domain.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-DNDEBUG",str(work/"domain.cpp"),"-o",str(work/"domain")],check=True)
for z in profiles:
    file=work/(stem(z)+".in")
    t=time.monotonic()
    proc=subprocess.run([str(work/"domain"),*map(str,z),str(file),str(max(1,len(file.read_text().splitlines())//100))],
                        capture_output=True,text=True,check=True)
    print(z,proc.stdout.strip(),"seconds",round(time.monotonic()-t,3),flush=True)
```
