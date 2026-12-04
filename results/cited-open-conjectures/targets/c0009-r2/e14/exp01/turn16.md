```python
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from collections import Counter
import subprocess
import numpy as np
import networkx as nx

# Combine the global order DAG and the fixed-cut search: a transition
# removed at ANY cut depth is unavailable inside EVERY later fixed cut.
# Start the product-of-DAGs search only after restricting both factors.
G=nx.from_graph6_bytes(b"J@JGirWwdE?")
A=nx.to_numpy_array(G,nodelist=range(11),dtype=np.int16)
cl=list(nx.find_cliques(nx.complement(G)))
ranges=[(1,1),(1,4),(1,4),(1,6),(2,6),(5,6),(5,6),(1,6),(1,5),(1,1),(1,6)]
W=np.array(list(product(*(range(a,b+1) for a,b in ranges))),np.int16)
W=W[W.sum(1)==32];D=W@A;H=(D==13).astype(np.int16)
ok=(D.max(1)==13)&((W*D).sum(1)==388)&(((H@A)*H).sum(1)==0)
for c in cl:ok &= W[:,c].sum(1)<=13
aut=[list(f[i] for i in range(11)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
W=sorted({min(tuple(w[p].tolist()) for p in aut) for w in W[ok]})
assert len(W)==121
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using B=uint8_t;using S=uint16_t;using U=uint32_t;using ar=array<int,11>;
using clk=chrono::steady_clock;
const int INF=10000;
int m,K,all,A[11],w[11],st[11],nc,cl[64],budget;
struct Z{array<B,11>a{},r{};B n=0;short e=0,tail=0,pre=0;S pos=0,live=0;};
vector<Z>d;vector<int>lev[33];
vector<pair<int,int>>rect;
bool allowg[14][14][14]={};
clk::time_point deadline,endcut;
int M(int n){int u=min(n,K);return (n-u)*(K-1)+u*(u-1)/2;}
int wt(int c,int p){int z=0;while(c){z+=d[p].a[__builtin_ctz((unsigned)c)];c&=c-1;}return z;}
int common(int x){int y=(1<<m)-1;while(x){y&=~A[__builtin_ctz((unsigned)x)];x&=x-1;}return y;}
bool reach(){
    vector<B>f(all+1),b(all+1);f[0]=b[all]=1;
    for(int p=0;p<all;p++)if(f[p])for(int ts=d[p].live;ts;ts&=ts-1)
        f[p+st[__builtin_ctz((unsigned)ts)]]=1;
    if(!f[all])return false;
    for(int p=all-1;p>=0;p--){
        if(!f[p]){d[p].live=0;continue;}
        for(int ts=d[p].live;ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts);
            if(b[p+st[t]])b[p]=1;else d[p].live^=1<<t;
        }
    }return true;
}
void init(){
    int n=1;for(int t=0;t<m;t++){st[t]=n;n*=w[t]+1;}
    all=n-1;d.resize(n);
    for(int c=1;c<1<<m;c++){int y=common(c);if(y&&common(y)==c)rect.emplace_back(c,y);}
    for(int g=0;g<14;g++)for(int s=0;s<8192;s++){
        bool hit[2]={};
        for(int o=0;o<2;o++){
            int last=-1;
            for(int j=0;j<14;j++){
                int v=j%2?13-j/2:j/2;if(o)v=13-v;
                if(last>=0&&(last==g||v==g)){
                    int u=last==g?v:last;hit[o]|=(s>>(u-(u>g)))&1;
                }last=v;
            }
        }
        if(hit[0]&&hit[1])allowg[g][__builtin_popcount((unsigned)s)]
            [__builtin_popcount((unsigned)(s&((1<<g)-1)))]=1;
    }
    ar a{};
    for(int p=0;p<n;p++){
        if(p)for(int t=0;t<m;t++){if(++a[t]<=w[t])break;a[t]=0;}
        auto&z=d[p];int t0=0;
        for(int t=0;t<m;t++){
            z.a[t]=a[t];z.n+=a[t];if(a[t]){z.pos|=1<<t;t0=t;}
            if(a[t]<w[t])z.live|=1<<t;
        }
        lev[z.n].push_back(p);if(!p)continue;
        z.e=d[p-st[t0]].e+z.n-wt(A[t0],p)-1;
        int tail=INF,pre=INF;
        for(int ts=z.pos;ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts),q=p-st[t],r=z.n==1?1:64;
            for(int us=d[q].pos;us;us&=us-1){
                int u=__builtin_ctz((unsigned)us),v=d[p-st[u]].r[t];
                if(!(A[t]>>u&1))v=max(v,1+d[q].r[u]);r=min(r,v);
            }
            z.r[t]=r;tail=min(tail,d[q].tail+r-1);pre=min(pre,(int)d[q].pre);
        }z.tail=tail;z.pre=max(pre,M(z.n)-2*z.e+tail);
    }
    int budget0=2*(M(32)-d[all].e);
    for(int p=0;p<all;p++){
        auto&z=d[p];int q=all-p;
        if(z.pre+d[q].pre>budget0){z.live=0;continue;}
        for(auto [x,y]:rect)if(2*min(wt(x,p),wt(y,q))>K){z.live=0;break;}
        if(!z.live)continue;
        if(K==13)for(int ts=z.live;ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts);
            for(int j=0;j<nc;j++)if(wt(cl[j],all)==13&&!(cl[j]>>t&1)){
                int b=cl[j]&A[t];
                if(!allowg[wt(cl[j],p)][wt(b,all)][wt(b,p)]){z.live^=1<<t;break;}
            }
        }
    }
}
struct E{int a,b,t,c,tail;bool on=true;};
struct Dg{
    int n;vector<int>gid,ff,bb;vector<E>e;vector<vector<int>>out,in;
    void index(){out.assign(n,{});in.assign(n,{});
        for(int i=0;i<(int)e.size();i++){out[e[i].a].push_back(i);in[e[i].b].push_back(i);}
    }
    int shortest(){
        ff.assign(n,INF);bb.assign(n,INF);ff.front()=bb.back()=0;
        for(int s=0;s<n;s++)if(ff[s]<INF)for(int i:out[s])if(e[i].on){
            auto&v=e[i];ff[v.b]=min(ff[v.b],ff[s]+v.c);}
        for(int s=n-1;s>=0;s--)for(int i:out[s])if(e[i].on){
            auto&v=e[i];bb[s]=min(bb[s],bb[v.b]+v.c);}
        return ff.back();
    }
    int via(int i)const{auto&v=e[i];return ff[v.a]+v.c+bb[v.b];}
    void trim(int lim){
        vector<int>map(n,-1),g;vector<E>v;
        for(int i=0;i<(int)e.size();i++)if(e[i].on&&via(i)<=lim){
            v.push_back(e[i]);map[e[i].a]=map[e[i].b]=0;}
        assert(map.front()==0&&map.back()==0);
        for(int s=0;s<n;s++)if(map[s]==0){map[s]=g.size();g.push_back(gid[s]);}
        for(auto&u:v){u.a=map[u.a];u.b=map[u.b];}
        gid.swap(g);e.swap(v);n=gid.size();index();
    }
};
struct Side{
    int id,other,n,k,off,base;ar step{},clip{};
    vector<int>g;vector<S>mask;vector<short>f,b;
    struct Test{int x,q;vector<int>cx,cy;int y;};
    Side(int p):id(p),other(all-p),n(1),k(d[p].n){
        for(int t=0;t<m;t++){step[t]=n;n*=1+d[p].a[t];clip[t]=K-1-2*(32-k-wt(A[t],other));}
        off=M(k)-2*d[id].e;base=max(0,d[id].pre-off);
        g.resize(n);mask.resize(n);f.assign(n,INF);b.assign(n,INF);
    }
    int cost(int s,int t)const{return max({d[id-g[s]].r[t]-1,K-2-2*d[g[s]].n,clip[t]});}
    int build(int limit){
        if(base>limit)return INF;
        vector<Test>T;
        for(auto [x,y]:rect){
            int p=wt(x,id),q=wt(y,other);if(!p||!q)continue;
            if(2*min(p,q)>K)return INF;
            Test u{x,q,{},{},y};
            for(int j=0;j<nc;j++){
                int a=cl[j]&x,b=cl[j]&y;
                if(wt(a,id)+min(2*q,2*p+1)>K)u.cx.push_back(a);
                if(wt(b,id)+min(2*p,2*q+1)>K)u.cy.push_back(b);
            }T.push_back(u);
        }
        ar a{};int orig=0;f[0]=0;
        for(int s=0;s<n;s++){
            if(s)for(int t=0;t<m;t++){orig+=st[t];if(++a[t]<=d[id].a[t])break;
                orig-=a[t]*st[t];a[t]=0;}
            g[s]=orig;if(f[s]>limit||s==n-1)continue;
            int rem=id-orig,ts=d[orig].live&d[rem].pos;
            for(auto&u:T){
                if(!ts)break;
                int p=wt(u.x,orig),l=min(2*u.q,2*p+1),r=min(2*p,2*u.q+1);
                for(int c:u.cx)if(l+wt(c,rem)>K){ts=0;break;}
                for(int c:u.cy)if(r+wt(c,rem)>K){ts=0;break;}
                for(int xs=u.x&ts;xs;xs&=xs-1){
                    int t=__builtin_ctz((unsigned)xs);if(l+d[rem].r[t]>K)ts^=1<<t;
                }
            }
            mask[s]=ts;
            for(;ts;ts&=ts-1){int t=__builtin_ctz((unsigned)ts),v=s+step[t];
                f[v]=min((int)f[v],f[s]+cost(s,t));}
        }return max(base,(int)f.back());
    }
    void mark(int lim,vector<S>*used,bool rev,Dg*dst){
        b.back()=0;
        if(dst){dst->n=n;dst->gid=g;}
        for(int s=n-2;s>=0;s--)for(int ts=mask[s];ts;ts&=ts-1){
            int t=__builtin_ctz((unsigned)ts),v=s+step[t],k=cost(s,t),c=k+b[v];
            b[s]=min((int)b[s],c);if(f[s]+c>lim)continue;
            if(used)(*used)[rev?all-g[s]-st[t]:g[s]]|=1<<t;
            if(dst)dst->e.push_back({s,v,t,k,d[id-g[s]].r[t]});
        }
        if(dst){dst->index();dst->shortest();dst->trim(lim);}
    }
};
vector<short>cheap(int k){
    vector<short>f(all+1);
    for(int n=1;n<=k;n++)for(int p:lev[n]){
        int b=INF;for(int ts=d[p].pos;ts;ts&=ts-1){int t=__builtin_ctz((unsigned)ts);
            b=min(b,f[p-st[t]]+max(d[p].r[t]-1,K-2-2*(k-n)));}f[p]=b;
    }return f;
}
U lo(int n){return n<=0?0U:((1U<<n)-1);}
int high(U a){return a?32-__builtin_clz(a):0;}
struct Four{U a,b,c,d;};
Four cell(U a,U b,U c,U d,bool red){
    if(!(a&&b&&c&&d))return {};
    if(!red){U p=a&c,q=b&d;return p&&q?Four{p,q,p,q}:Four{};}
    U eq=a&b&(c>>1)&(d>>1),aa=a&c&(d>>1)&~((b&-b)*2-1),bb=b&d&(c>>1)&~((a&-a)*2-1);
    return {eq|aa|(a&lo(high(bb)-1)),eq|bb|(b&lo(high(aa)-1)),
            (eq<<1)|aa|(bb<<1),(eq<<1)|(aa<<1)|bb};
}
vector<U>ports(const Dg&a,const Dg&b){
    vector<U>P((long long)a.e.size()*b.n);
    for(int i=0;i<(int)a.e.size();i++){
        auto&e=a.e[i];int g=a.gid[e.a];
        for(int s=0;s<b.n;s++){
            int h=b.gid[s];int r=d[all-g-h].r[e.t];
            if(s==b.n-1)r=max(r,e.tail);
            P[(long long)i*b.n+s]=lo(min({K+1-r,2*d[g].n+2,2*d[h].n+1}));
        }
    }return P;
}
int demand(Dg&a,const Dg&b,vector<U>&P,int other){
    int ch=0;
    for(int i=0;i<(int)a.e.size();i++)if(a.e[i].on){
        auto&e=a.e[i];U&z=P[(long long)(i+1)*b.n-1];U old=z;
        int maxcost=budget-other-(a.via(i)-e.c);
        z&=~lo(min(K,max(0,K-maxcost-1)));
        if(!z){e.on=false;ch++;}else if(K-high(z)>e.c){e.c=K-high(z);ch++;}
        ch+=old!=z;
    }return ch;
}
int filter(Dg&x,Dg&y,vector<U>&X,vector<U>&Y){
    vector<U>xi(X.size()),xo(X.size()),yi(Y.size()),yo(Y.size());
    int nx=x.e.size(),ny=y.e.size();
    for(int i=0;i<nx;i++)if(x.e[i].on){xi[(long long)i*y.n]=1;xo[(long long)(i+1)*y.n-1]=lo(K);}
    for(int j=0;j<ny;j++)if(y.e[j].on){yi[(long long)j*x.n]=1;yo[(long long)(j+1)*x.n-1]=lo(K);}
    for(int i=0;i<nx;i++)if(x.e[i].on){
        auto&e=x.e[i];auto ib=(long long)i*y.n;
        for(int j=0;j<ny;j++)if(y.e[j].on){
            auto&f=y.e[j];auto jb=(long long)j*x.n;
            auto z=cell(X[ib+f.a],Y[jb+e.a],X[ib+f.b],Y[jb+e.b],!(A[e.t]>>f.t&1));
            xo[ib+f.a]|=z.a;yo[jb+e.a]|=z.b;xi[ib+f.b]|=z.c;yi[jb+e.b]|=z.d;
        }
    }
    int ch=0;for(size_t i=0;i<X.size();i++){U v=X[i]&xi[i]&xo[i];ch+=v!=X[i];X[i]=v;}
    for(size_t i=0;i<Y.size();i++){U v=Y[i]&yi[i]&yo[i];ch+=v!=Y[i];Y[i]=v;}
    return ch;
}
long long nodes=0;vector<int>witness;
int dfs(Dg&x,Dg&y){
    if(clk::now()>endcut)return -1;
    nodes++;int a=x.shortest(),b=y.shortest();if(a+b>budget)return 0;
    x.trim(budget-b);y.trim(budget-a);
    if((long long)x.e.size()*y.e.size()<=500000){
        auto X=ports(x,y),Y=ports(y,x);
        for(int i=0;i<60;i++){
            a=x.shortest();b=y.shortest();if(a+b>budget)return 0;
            int c=demand(x,y,X,b)+demand(y,x,Y,a);
            c+=filter(x,y,X,Y);if(!c)break;
        }
        a=x.shortest();b=y.shortest();if(a+b>budget)return 0;
        x.trim(budget-b);y.trim(budget-a);
    }
    vector<int>pick;bool side=false;double best=0;
    for(int o=0;o<2;o++){
        auto&q=o?y:x;vector<vector<int>>levels(17);
        for(int s=0;s<q.n;s++)levels[d[q.gid[s]].n].push_back(s);
        for(int k=1;k<16;k++)if(levels[k].size()>1){
            double score=(double)q.e.size()*k*(16-k)/(8+levels[k].size());
            if(score>best){best=score;side=o;pick=levels[k];}
        }
    }
    if(pick.empty()){
        vector<int>v(32);
        for(int o=0;o<2;o++){auto&q=o?y:x;for(auto&e:q.e){
            int k=d[q.gid[e.a]].n;v[o?31-k:k]=e.t;}}
        int L[32],R[32];
        for(int j=0;j<32;j++){L[j]=R[j]=1;
            for(int i=j-1;i>=0;i--){
                int p=R[i],q=L[i+1];bool red=!(A[v[i]]>>v[j]&1);
                L[i]=red?max(q,1+p):q;R[i]=red?max(p,1+q):p;
                if(max(L[i],R[i])>K)return 0;
            }}
        witness=v;return 1;
    }
    for(int keep:pick){
        Dg a=x,b=y;auto&q=side?b:a;int n=d[q.gid[keep]].n;
        for(auto&e:q.e)if((d[q.gid[e.a]].n==n&&e.a!=keep)||(d[q.gid[e.b]].n==n&&e.b!=keep))e.on=false;
        int r=dfs(a,b);if(r)return r;
    }return 0;
}
int sweep(int k,bool full,int per){
    auto f=cheap(k),g=k==16?f:cheap(32-k);vector<S>used(all+1);
    int poss=0,skip=0,done=0;
    for(int p:lev[k]){
        if(k==16&&p>all-p)continue;
        if(!d[p].live)continue;
        if(clk::now()>deadline){cout<<"incomplete depth "<<k<<" retained "<<poss<<" exhausted "<<done<<endl;return -1;}
        int q=all-p;budget=32*(K-1)-2*(d[all].e-d[p].e-d[q].e);
        int l0=max((int)f[p],d[p].pre+2*d[p].e-M(k)),r0=max((int)g[q],d[q].pre+2*d[q].e-M(32-k));
        if(l0+r0>budget)continue;
        Side L(p);int l=L.build(budget-r0);if(l+r0>budget)continue;
        Side R(q);int r=R.build(budget-l);if(l+r>budget)continue;
        poss++;
        if(full){
            Dg x,y;L.mark(budget-r,nullptr,false,&x);R.mark(budget-l,nullptr,false,&y);
            endcut=min(deadline,clk::now()+chrono::milliseconds(per));
            int state=dfs(x,y);if(state==1)return 1;
            if(state<0)skip++;else done++;
        }else{L.mark(budget-r,&used,false,nullptr);R.mark(budget-l,&used,k!=16,nullptr);}
    }
    if(full){cout<<"final exhausted "<<done<<" of "<<poss<<" timed "<<skip<<" nodes "<<nodes<<endl;return skip?-1:0;}
    for(int p=0;p<all;p++)for(int ts=d[p].live;ts;ts&=ts-1){
        int t=__builtin_ctz((unsigned)ts),q=all-p-st[t];
        if(!(((k==16?(used[p]|used[q]):(used[p]&used[q]))>>t)&1))d[p].live^=1<<t;
    }
    return reach()?2:0;
}
int main(int argc,char**argv){
    K=atoi(argv[1]);int ms=atoi(argv[2]),per=atoi(argv[3]),fix=atoi(argv[4]);
    cin>>m>>nc;for(int t=0;t<m;t++)cin>>w[t];for(int t=0;t<m;t++)cin>>A[t];for(int j=0;j<nc;j++)cin>>cl[j];
    init();
    if(fix){
        vector<int>v(32);for(int&t:v)cin>>t;
        vector<S>use(all+1);
        for(int o=0;o<2;o++){int p=0;for(int t:v){use[p]|=1<<t;p+=st[t];}reverse(v.begin(),v.end());}
        for(int p=0;p<all;p++)d[p].live&=use[p];
    }
    deadline=clk::now()+chrono::milliseconds(ms);int status=reach()?2:0;
    for(int k:{16,12,10,14,11,13,16})if(status==2)status=sweep(k,false,per);
    if(status==2)status=sweep(16,true,per);
    cout<<(status==1?"SAT":status==0?"UNSAT":"OPEN")<<endl;
    if(status==1){for(int t:witness)cout<<t<<" ";cout<<endl;}
}
'''
def run(exe,w,cap,ms,per,word=()):
    a=[sum(1<<j for j in G[i]) for i in range(11)]
    C=[sum(1<<t for t in c) for c in cl]
    tm=monotonic()
    p=subprocess.run([str(exe),str(cap),str(ms),str(per),str(int(bool(word)))],
                     input=" ".join(map(str,[11,len(C),*w,*a,*C,*word])),
                     text=True,capture_output=True,check=True,timeout=ms/1000+15)
    print("weights",w,"cap",cap,"sec",round(monotonic()-tm,2),p.stdout.strip(),flush=True)
    lines=p.stdout.splitlines()
    if "SAT" in lines:
        v=list(map(int,lines[-1].split()))
        assert tuple(v.count(t) for t in range(11))==tuple(w)
        B=lambda i,j:a[v[i]]>>v[j]&1
        L,R={},{}
        for j in range(32):
            L[j,j]=R[j,j]=1
            for i in reversed(range(j)):
                x,y=R[i,j-1],L[i+1,j]
                L[i,j],R[i,j]=(y,x) if B(i,j) else (max(y,x+1),max(x,y+1))
        ranks=max(L.values()),max(R.values())
        mask=sum(B(i,j)<<k for k,(i,j) in enumerate(combinations(range(32),2)))
        tri=sum(B(i,j)&B(j,k)&B(i,k) for i,j,k in combinations(range(32),3))
        assert max(ranks)<=cap and tri==0 and mask.bit_count()==194
        if cap==13:print("COUNTEREXAMPLE:",hex(mask),"ranks",ranks,"blue triangles",tri,"of 4960",
                         "word",v,flush=True)
        return "SAT"
    return lines[-1]
with TemporaryDirectory(prefix="jointcuts194-") as tmp:
    path=Path(tmp);(path/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    near=[4,0,4,6,1,6,4,6,1,6,3,3,6,3,4,10,3,9,7,10,10,7,5,7,5,7,5,7,5,2,8,5]
    assert run(path/"s",W[101],14,15000,1000,near)=="SAT"
    start=monotonic();statuses={}
    for i in sorted(range(3,124),key=lambda j:(np.prod(np.array(W[j-3])+1),j)):
        rem=247-(monotonic()-start)
        if rem<3:break
        statuses[i]=run(path/"s",W[i-3],13,int(1000*min(rem,48)),2000)
        if statuses[i]=="SAT":break
    print("Whole-graph results:",statuses,dict(Counter(statuses.values())))
```
