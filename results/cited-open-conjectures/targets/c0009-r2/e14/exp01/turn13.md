```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from time import monotonic
import subprocess
import networkx as nx

# Keep a SET of possible ranks at each crossing-grid port, rather than only
# its lower bound. On a red crossing with inputs p,q, the three possibilities
# p<q, p=q, p>q give outputs (q+1,q), (p+1,p+1), (p,p+1).
# Filter all four ports in both directions. The total crossing-edge demand
# also gives LOWER bounds on final port ranks, not only upper bounds.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using clk=chrono::steady_clock;
using ar=array<int,11>;
using U=uint32_t;
using B=uint8_t;
const int INF=10000;
int m,K,all,A[11],w[11],st[11],nc,C[64],budget;
int gap[14][14][14]={};
vector<array<B,11>> lowerR;
bool red(int t,int u){return !(A[t]>>u&1);}
int wt(int set,const ar&a){
    int z=0;while(set){int t=__builtin_ctz((unsigned)set);set&=set-1;z+=a[t];}return z;
}
ar dec(int p){ar a{};for(int t=0;t<m;t++)a[t]=p/st[t]%(1+w[t]);return a;}
int common(int x){int y=(1<<m)-1;while(x){y&=~A[__builtin_ctz((unsigned)x)];x&=x-1;}return y;}
vector<pair<int,int>>rect;
void init(){
    int n=1;for(int t=0;t<m;t++){st[t]=n;n*=w[t]+1;}
    all=n-1;lowerR.resize(n);
    ar a{};
    for(int p=1;p<n;p++){
        for(int t=0;t<m;t++){if(++a[t]<=w[t])break;a[t]=0;}
        for(int t=0;t<m;t++)if(a[t]){
            int b=100;
            for(int u=0;u<m;u++)if(a[u]>(t==u)){
                int z=lowerR[p-st[u]][t];
                if(red(t,u))z=max(z,1+lowerR[p-st[t]][u]);
                b=min(b,z);
            }
            lowerR[p][t]=b==100?1:b;
        }
    }
    for(int x=1;x<(1<<m);x++){int y=common(x);if(y&&common(y)==x)rect.emplace_back(x,y);}
    for(int k=0;k<14;k++)for(int s=0;s<8192;s++){
        bool hit[2]={};
        for(int o=0;o<2;o++){
            int last=-1;
            for(int j=0;j<14;j++){
                int v=j%2?13-j/2:j/2;if(o)v=13-v;
                if(last>=0 && (last==k||v==k)){
                    int u=last==k?v:last;hit[o]|=(s>>(u-(u>k)))&1;
                }
                last=v;
            }
        }
        if(hit[0]&&hit[1])gap[k][__builtin_popcount((unsigned)s)]
            [__builtin_popcount((unsigned)(s&((1<<k)-1)))]=1;
    }
}
U low(int k){return k<=0?0U:((1U<<k)-1);}
int highest(U a){return a?32-__builtin_clz(a):0;}
struct E{int a,b,t,c,tail;bool on=true;};
struct D{
    ar h{};int n;vector<int>lv,gid,ff,bb;
    vector<E>e;vector<vector<int>>out,in;
    void index(){
        out.assign(n,{});in.assign(n,{});
        for(int i=0;i<(int)e.size();i++){out[e[i].a].push_back(i);in[e[i].b].push_back(i);}
    }
    void build(int id,const vector<int>&fixed){
        h=dec(id);ar other=dec(all-id),step{},deg{};n=1;
        for(int t=0;t<m;t++){step[t]=n;n*=1+h[t];deg[t]=16-wt(A[t],other);}
        lv.resize(n);gid.resize(n);
        struct Test{int x,y,q;vector<int>cx,cy;};vector<Test>test;
        for(auto [x,y]:rect){
            int p=wt(x,h),q=wt(y,other);if(!p||!q)continue;
            Test b{x,y,q,{},{}};
            for(int j=0;j<nc;j++){
                int c=C[j]&x,d=C[j]&y;
                if(wt(c,h)+min(2*q,2*p+1)>K)b.cx.push_back(c);
                if(wt(d,h)+min(2*p,2*q+1)>K)b.cy.push_back(d);
            }
            test.push_back(b);
        }
        for(int s=0;s<n;s++){
            ar a{},rem{};int mask=0;
            for(int t=0;t<m;t++){
                a[t]=s/step[t]%(1+h[t]);rem[t]=h[t]-a[t];
                gid[s]+=a[t]*st[t];lv[s]+=a[t];if(rem[t])mask|=1<<t;
            }
            if(!mask)continue;
            if(!fixed.empty())mask&=1<<fixed[lv[s]];
            for(auto&b:test){
                int p=wt(b.x,a),lr=min(2*b.q,2*p+1),rl=min(2*p,2*b.q+1);
                for(int c:b.cx)if(wt(c,rem)+lr>K){mask=0;break;}
                for(int c:b.cy)if(wt(c,rem)+rl>K){mask=0;break;}
                if(!mask)break;
                for(int ts=mask&b.x;ts;ts&=ts-1){
                    int t=__builtin_ctz((unsigned)ts);
                    if(lr+lowerR[id-gid[s]][t]>K)mask^=1<<t;
                }
            }
            for(int t=0;t<m;t++)if(mask>>t&1){
                bool ok=true;
                if(K==13)for(int j=0;j<nc;j++)if(!(C[j]>>t&1)&&wt(C[j],dec(all))==13){
                    int k=wt(C[j],a),b=wt(C[j]&A[t],dec(all));
                    if(!gap[k][b][wt(C[j]&A[t],a)]){ok=false;break;}
                }
                if(!ok)continue;
                int tail=lowerR[id-gid[s]][t];
                e.push_back({s,s+step[t],t,max({tail-1,K-2-2*lv[s],K-1-2*deg[t]}),tail});
            }
        }
        index();
    }
    int shortest(){
        ff.assign(n,INF);bb.assign(n,INF);ff.front()=bb.back()=0;
        for(int s=0;s<n;s++)if(ff[s]<INF)
            for(int i:out[s])if(e[i].on){auto&z=e[i];ff[z.b]=min(ff[z.b],ff[s]+z.c);}
        for(int s=n-1;s>=0;s--)for(int i:out[s])if(e[i].on){
            auto&z=e[i];bb[s]=min(bb[s],bb[z.b]+z.c);
        }
        return ff.back();
    }
    int via(int i)const{auto&z=e[i];return ff[z.a]+z.c+bb[z.b];}
    void trim(int allowance){
        vector<int>mp(n,-1),l,g;vector<E>v;
        for(int i=0;i<(int)e.size();i++)if(e[i].on&&via(i)<=allowance){
            v.push_back(e[i]);mp[e[i].a]=mp[e[i].b]=0;
        }
        assert(mp.front()==0&&mp.back()==0);
        for(int s=0;s<n;s++)if(mp[s]==0){mp[s]=l.size();l.push_back(lv[s]);g.push_back(gid[s]);}
        for(auto&f:v){f.a=mp[f.a];f.b=mp[f.b];}
        n=l.size();lv.swap(l);gid.swap(g);e.swap(v);index();
    }
    void tails(){
        int ne=e.size();
        if((long long)ne*n>1800000)return;
        vector<B>H((long long)ne*n,64),J((long long)ne*n,64);
        for(int s=n-1;s>=0;s--)for(int t=s+1;t<n;t++)if(lv[t]>lv[s]){
            for(int i:out[s]){
                auto &u=e[i];int z=64;
                if(u.b==t)z=1;
                else if(lv[t]>lv[s]+1)for(int j:in[t]){
                    auto&v=e[j];int h=H[(long long)i*n+v.a];
                    if(red(u.t,v.t))h=max(h,1+J[(long long)j*n+u.b]);
                    z=min(z,h);
                }
                H[(long long)i*n+t]=z;
            }
            for(int j:in[t]){
                auto &v=e[j];int z=64;
                if(v.a==s)z=1;
                else if(lv[t]>lv[s]+1)for(int i:out[s]){
                    auto &u=e[i];int h=J[(long long)j*n+u.b];
                    if(red(u.t,v.t))h=max(h,1+H[(long long)i*n+v.a]);
                    z=min(z,h);
                }
                J[(long long)j*n+s]=z;
            }
        }
        for(int i=0;i<ne;i++){
            e[i].tail=max(e[i].tail,(int)H[(long long)i*n+n-1]);
            if(e[i].tail>K)e[i].on=false;
            e[i].c=max(e[i].c,e[i].tail-1);
        }
    }
};
// Bits are rank-1. The extreme bits suffice for the strict inequality
// cases even when the ports' domains have holes.
struct Four{U a,b,c,d;};
inline Four support(U a,U b,U c,U d,bool isred){
    if(!(a&&b&&c&&d))return {};
    if(!isred){U p=a&c,q=b&d;return p&&q?Four{p,q,p,q}:Four{};}
    U eq=a&b&(c>>1)&(d>>1);
    U higha=a&c&(d>>1)&~((b&-b)*2-1);
    U highb=b&d&(c>>1)&~((a&-a)*2-1);
    U smalla=highb?a&low(highest(highb)-1):0;
    U smallb=higha?b&low(highest(higha)-1):0;
    return {eq|higha|smalla,eq|highb|smallb,(eq<<1)|higha|(highb<<1),(eq<<1)|(higha<<1)|highb};
}
clk::time_point deadline;
long long visits=0,passes=0,largest=0;
vector<int>witness;
void startports(D&a,D&b,vector<U>&X){
    X.resize((long long)a.e.size()*b.n);
    for(int i=0;i<(int)a.e.size();i++){
        auto&e=a.e[i];
        for(int t=0;t<b.n;t++){
            int r=lowerR[all-a.gid[e.a]-b.gid[t]][e.t];
            if(t==b.n-1)r=max(r,e.tail);
            X[(long long)i*b.n+t]=low(min({K+1-r,2*a.lv[e.a]+2,2*b.lv[t]+1}));
        }
    }
}
bool ends(D&a,const D&b,vector<U>&X,int other){
    for(int i=0;i<(int)a.e.size();i++)if(a.e[i].on){
        auto&e=a.e[i];U&z=X[(long long)(i+1)*b.n-1];
        // All other ports have at least their shortest-path charges.
        int maxcost=budget-other-(a.via(i)-e.c);
        int required=K-maxcost;
        z&=~low(min(K,max(0,required-1)));
        if(!z)e.on=false;
        else e.c=max(e.c,K-highest(z));
    }
    return a.shortest()<INF;
}
int arc(D&x,D&y,vector<U>&X,vector<U>&Y,bool seam){
    int nx=x.e.size(),ny=y.e.size();long long count=(long long)nx*ny;
    vector<U>xi(X.size()),xo(X.size()),yi(Y.size()),yo(Y.size());
    for(int i=0;i<nx;i++)if(x.e[i].on){xi[(long long)i*y.n]=1;xo[(long long)(i+1)*y.n-1]=low(K);}
    for(int j=0;j<ny;j++)if(y.e[j].on){yi[(long long)j*x.n]=1;yo[(long long)(j+1)*x.n-1]=low(K);}
    for(int i=0;i<nx;i++)if(x.e[i].on){
        auto&e=x.e[i];long long ib=(long long)i*y.n;
        for(int j=0;j<ny;j++)if(y.e[j].on){
            auto&f=y.e[j];long long jb=(long long)j*x.n;
            auto z=support(X[ib+f.a],Y[jb+e.a],X[ib+f.b],Y[jb+e.b],red(e.t,f.t));
            xo[ib+f.a]|=z.a;yo[jb+e.a]|=z.b;xi[ib+f.b]|=z.c;yi[jb+e.b]|=z.d;
        }
    }
    int changes=0;
    for(size_t p=0;p<X.size();p++){U z=X[p]&xi[p]&xo[p];changes+=z!=X[p];X[p]=z;}
    for(size_t p=0;p<Y.size();p++){U z=Y[p]&yi[p]&yo[p];changes+=z!=Y[p];Y[p]=z;}
    auto strip=[&](D&a,D&b,vector<U>&P){
        // At seam t the first block of columns has 2E demand. A row
        // can supply at most max(P)-1; a column can supply at most its
        // final rank minus one. For the unprocessed block the row has
        // at most K-tail+1-min(P) further increments available.
        int ne=a.e.size();
        vector<int>cost(ne),f(a.n),g(a.n);
        for(int t=1;t<b.n-1;t++){
            auto prefix=dec(b.gid[t]);
            for(int first=0;first<2;first++){
                ar block=prefix;
                if(!first)for(int k=0;k<m;k++)block[k]=b.h[k]-block[k];
                int ncol=first?b.lv[t]:16-b.lv[t],edges=0;ar deg{};
                for(int k=0;k<m;k++){deg[k]=ncol-wt(A[k],block);edges+=a.h[k]*deg[k];}
                int maxcost=(16+ncol)*(K-1)-2*edges-(first?b.ff[t]:b.bb[t]);
                fill(f.begin(),f.end(),INF);f[0]=0;
                for(int s=0;s<a.n;s++)for(int i:a.out[s])if(a.e[i].on){
                    auto&u=a.e[i];U z=P[(long long)i*b.n+t];
                    if(!z){cost[i]=INF;continue;}
                    int c=first?K-highest(z):u.tail-1+__builtin_ctz(z);
                    cost[i]=max(c,K-1-2*deg[u.t]);
                    f[u.b]=min(f[u.b],f[s]+cost[i]);
                }
                if(f.back()>maxcost){
                    for(int j:b.in[t])if(b.e[j].on){b.e[j].on=false;changes++;}
                    for(int j:b.out[t])if(b.e[j].on){b.e[j].on=false;changes++;}
                    break;
                }
                fill(g.begin(),g.end(),INF);g.back()=0;
                for(int s=a.n-1;s>=0;s--)for(int i:a.out[s])if(a.e[i].on){
                    auto&u=a.e[i];g[s]=min(g[s],g[u.b]+cost[i]);
                    int lim=maxcost-f[s]-g[u.b];U &z=P[(long long)i*b.n+t],old=z;
                    if(cost[i]>lim)z=0;
                    else if(first)z&=~low(min(K,max(0,K-lim-1)));
                    else z&=low(min(K,lim-u.tail+2));
                    changes+=old!=z;
                }
            }
        }
    };
    if(seam){strip(x,y,X);strip(y,x,Y);}
    passes++;return changes;
}
int exact(const vector<int>&v){
    int L[32],R[32],k=1;
    for(int j=0;j<32;j++){L[j]=R[j]=1;
        for(int i=j-1;i>=0;i--){
            int x=R[i],y=L[i+1];bool a=red(v[i],v[j]);
            L[i]=a?max(y,1+x):y;R[i]=a?max(x,1+y):x;k=max({k,L[i],R[i]});
        }
    }return k;
}
int solve(D&x,D&y){
    visits++;
    if(clk::now()>deadline)return -1;
    for(int i=0;i<3;i++){
        int a=x.shortest(),b=y.shortest();if(a+b>budget)return 0;
        x.trim(budget-b);y.trim(budget-a);
        if(i==0){x.tails();y.tails();}
    }
    long long nxy=(long long)x.e.size()*y.e.size();
    largest=max(largest,nxy);
    if(nxy<=2500000){
        vector<U>X,Y;startports(x,y,X);startports(y,x,Y);
        for(int it=0;it<55;it++){
            if(clk::now()>deadline)return -1;
            int a=x.shortest(),b=y.shortest();if(a+b>budget)return 0;
            if(!ends(x,y,X,b)||!ends(y,x,Y,a))return 0;
            if(x.ff.back()+y.ff.back()>budget)return 0;
            int c=arc(x,y,X,Y,true);
            if(!c)break;
        }
    }
    int sx=x.shortest(),sy=y.shortest();if(sx+sy>budget)return 0;
    x.trim(budget-sy);y.trim(budget-sx);
    // Split on one entire multiset at a middle depth, rather than on
    // individual first letters. This shrinks BOTH parts of its order DAG.
    D *pick=nullptr;vector<int>states;double best=0;
    for(D*a:{&x,&y}){
        vector<vector<int>>v(17);for(int s=0;s<a->n;s++)v[a->lv[s]].push_back(s);
        for(int l=1;l<16;l++)if(v[l].size()>1){
            double score=(double)(l*(16-l))*a->e.size()/(8.0+v[l].size());
            if(nxy>2500000)score=(double)(l*(16-l))*a->e.size();
            if(score>best){best=score;states=v[l];pick=a;}
        }
    }
    if(!pick){
        vector<int>v(32);
        for(int o=0;o<2;o++){
            auto&a=o?y:x;
            for(auto&e:a.e)v[o?31-a.lv[e.a]:a.lv[e.a]]=e.t;
        }
        if(exact(v)<=K){witness=v;return 1;}return 0;
    }
    int l=pick->lv[states[0]];
    for(int keep:states){
        D a=x,b=y;D&q=pick==&x?a:b;
        for(auto&e:q.e)if((q.lv[e.a]==l&&e.a!=keep)||(q.lv[e.b]==l&&e.b!=keep))e.on=false;
        int r=solve(a,b);if(r)return r;
    }
    return 0;
}
int main(int argc,char**argv){
    K=atoi(argv[1]);int ms=atoi(argv[2]),id=atoi(argv[3]),fix=atoi(argv[4]);
    cin>>m>>nc;for(int i=0;i<m;i++)cin>>w[i];for(int i=0;i<m;i++)cin>>A[i];
    for(int i=0;i<nc;i++)cin>>C[i];
    init();vector<int>a,b;
    if(fix){a.resize(16);b.resize(16);for(int&t:a)cin>>t;for(int&t:b)cin>>t;
        reverse(b.begin(),b.end());id=0;for(int t:a)id+=st[t];}
    D x,y;x.build(id,(fix&1)?a:vector<int>());y.build(all-id,(fix&2)?b:vector<int>());
    int ec=0;for(int t=0;t<m;t++)ec+=x.h[t]*(16-wt(A[t],y.h));
    budget=32*(K-1)-2*ec;deadline=clk::now()+chrono::milliseconds(ms);
    int r=solve(x,y);
    cout<<(r==1?"SAT":r==0?"UNSAT":"OPEN")<<" nodes "<<visits<<" passes "<<passes
        <<" largest trimmed product "<<largest<<endl;
    if(r==1){for(int t:witness)cout<<t<<" ";cout<<endl;}
}
'''
def run(exe,g,w,cap,seconds,split=0,fix=0,word=()):
    G=nx.from_graph6_bytes(g.encode())
    A=[sum(1<<j for j in G[i]) for i in range(len(G))]
    C=[sum(1<<t for t in c) for c in nx.find_cliques(nx.complement(G))]
    p=subprocess.run([str(exe),str(cap),str(int(seconds*1000)),str(split),str(fix)],
                     input=" ".join(map(str,[len(w),len(C),*w,*A,*C,*word])),
                     text=True,capture_output=True,check=True,timeout=seconds+15)
    lines=p.stdout.splitlines()
    print("profile",w,"cut",split,"cap",cap,"fixed",fix,lines[0],flush=True)
    if lines[0].startswith("SAT"):
        v=list(map(int,lines[1].split()))
        assert len(v)==32 and tuple(v.count(t) for t in range(len(w)))==tuple(w)
        if not fix:
            idx=0;s=1
            for t,ww in enumerate(w):idx+=s*v[:16].count(t);s*=ww+1
            assert idx==split
        B=lambda i,j:(A[v[i]]>>v[j])&1
        L,R={},{}
        for j in range(32):
            L[j,j]=R[j,j]=1
            for i in reversed(range(j)):
                x,y=R[i,j-1],L[i+1,j]
                L[i,j],R[i,j]=(y,x) if B(i,j) else (max(y,1+x),max(x,1+y))
        ranks=max(L.values()),max(R.values())
        assert max(ranks)<=cap
        mask=sum(B(i,j)<<k for k,(i,j) in enumerate(combinations(range(32),2)))
        tri=sum(B(i,j)&B(i,k)&B(j,k) for i,j,k in combinations(range(32),3))
        assert tri==0 and mask.bit_count()==194
        if cap==13:print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"triangles",tri,"of 4960",
                         "word",v,flush=True)
    return lines[0].split()[0]

with TemporaryDirectory(prefix="ranksets194-") as tmp:
    path=Path(tmp);(path/"test.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"test.cpp"),"-o",str(path/"test")],check=True)
    near=[4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
    assert run(path/"test","J@JGirWwdE?",[near.count(t) for t in range(11)],
               14,5,fix=3,word=near)=="SAT"
    w0=(2,5,4,4,5,3,3,6);w1=(2,5,4,5,5,3,3,5)
    tasks=[(w0,i) for i in (70522,81681,82416,116331)]+[
           (w1,i) for i in (46221,47136,97971,139710)]
    start=monotonic();statuses=[]
    for j,(w,i) in enumerate(tasks):
        sec=max(1,(247-(monotonic()-start))/(len(tasks)-j))
        status=run(path/"test","G`UkbC",w,13,min(sec,55),split=i)
        statuses.append((i,status))
        if status=="SAT":break
    print("Eight previously unresolved cuts:",statuses,flush=True)
```
