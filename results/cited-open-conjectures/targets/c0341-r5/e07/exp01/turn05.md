```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Compress the search by the cycle matroid of the expanded primal.
# Its dual matroid is graphic: delete zero coordinates and replace each
# remaining dual edge by L parallel copies. Thus parallel coordinates can
# be aggregated, and different embeddings of the same abstract weighted
# dual need only be tested once. Whitney twists preserve (a:b)-colorability:
# a palette permutation can interchange the two terminal b-sets. One-point
# sums and disjoint unions also have the same colorability criterion.
# Every resulting simple planar support completes to a simple triangulation
# on the same ten vertices. Include disconnected supports in this search.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using M=unsigned;using Row=array<unsigned char,24>;
int pc(U x){return __builtin_popcountll(x);}int ix(U x){return __builtin_ctzll(x);}
int A[45],B[45],eid[10][10]; U edge(int p,int q){return 1ull<<eid[p][q];}
using Tri=array<int,16>;
vector<Tri> tris;
U graph(const Tri&t){
    U g=0;for(int f:t)for(int m=f;m;m&=m-1)for(int h=m&(m-1);h;h&=h-1)
        g|=edge(ix(m),ix(h));return g;
}
struct Canon{
    int adj[10]{};U best=~0ull;
    Canon(U g){for(;g;g&=g-1){int j=ix(g);adj[A[j]]|=1<<B[j];adj[B[j]]|=1<<A[j];}
        refine({},1);}
    void refine(array<int,10> c,int n){
        int seq[10];
        for(;;){
            U sig[10];
            for(int i=0;i<10;i++){U z=U(c[i])<<40;
                for(int m=adj[i];m;m&=m-1)z+=1ull<<(4*c[ix(m)]);
                sig[i]=z;seq[i]=i;
            }
            sort(seq,seq+10,[&](int a,int b){return sig[a]<sig[b];});
            int t=0;for(int i=0;i<10;i++){
                t+=(i && sig[seq[i]]!=sig[seq[i-1]]);c[seq[i]]=t;
            }
            if(t+1==n)break;n=t+1;
        }
        if(n==10){U z=0;for(int i=0;i<45;i++)
            if(adj[seq[A[i]]]>>seq[B[i]]&1)z|=1ull<<i;
            best=min(best,z);return;}
        int cnt[10]{},sel=-1;
        for(int x:c)cnt[x]++;
        for(int i=0;i<n;i++)if(cnt[i]>1&&(sel<0||cnt[i]<cnt[sel]))sel=i;
        for(int i=0;i<10;i++)if(c[i]==sel){auto d=c;d[i]=n;refine(d,n+1);}
    }
};
unordered_map<U,U> cache;
U canon(U g){auto it=cache.find(g);if(it!=cache.end())return it->second;
    U k=Canon(g).best;cache.emplace(g,k);return k;}
void triangulations(){
    int j=0;for(int a=0;a<10;a++)for(int b=a+1;b<10;b++){
        A[j]=a;B[j]=b;eid[a][b]=eid[b][a]=j++;}
    vector<int> t{7,11,13,14};
    for(int v=4;v<10;v++){int f=t.back();t.pop_back();
        for(int m=f;m;m&=m-1)t.push_back((f^(m&-m))|(1<<v));}
    Tri first;copy(t.begin(),t.end(),first.begin());tris.push_back(first);
    map<U,int> seen{{canon(graph(first)),0}};
    for(int i=0;i<int(tris.size());i++){
        auto t=tris[i];U g=graph(t);
        for(int h=0;h<16;h++)for(int k=0;k<h;k++){
            int both=t[h]&t[k];if(pc(both)!=2)continue;
            int diff=t[h]^t[k],p=ix(diff),q=ix(diff&(diff-1));U ne=edge(p,q);
            if(g&ne)continue;U old=edge(ix(both),ix(both&(both-1)));
            if(!seen.emplace(canon(g^old^ne),i).second)continue;
            auto s=t;s[h]=diff|(both&-both);s[k]=diff|(both&(both-1));tris.push_back(s);
        }
    }
    if(tris.size()!=233)abort();
}
struct Match{
    int n=0,id[24],a[24],b[24];M inc[10]{},all;vector<M> pm;
    Match(U g){
        for(;g;g&=g-1){int j=id[n]=ix(g);a[n]=A[j];b[n]=B[j];
            inc[a[n]]|=1u<<n;inc[b[n]]|=1u<<n;n++;}
        all=(1u<<n)-1;rec(1023,0);
    }
    void rec(int rem,M mask){
        if(!rem){pm.push_back(mask);return;}
        int p=ix(rem);for(M h=inc[p];h;h&=h-1){
            int j=ix(h),q=p^a[j]^b[j];
            if(rem>>q&1)rec(rem^(1<<p)^(1<<q),mask|(1u<<j));
        }
    }
    U unpack(M m){U g=0;for(;m;m&=m-1)g|=1ull<<id[ix(m)];return g;}
};
using Rep=pair<U,int>;map<U,Rep> layer[25];
void insert(U h,int t){if(h)layer[pc(h)].emplace(canon(h),Rep(h,t));}
void catalog(){
    triangulations();
    for(int i=0;i<233;i++){Match d(graph(tris[i]));M m=0;for(M p:d.pm)m|=p;
        insert(d.unpack(m),i);}
    for(int e=24;e>=5;e--)for(auto kv:layer[e]){
        auto [g,t]=kv.second;Match d(g);M child[24]{};
        for(M p:d.pm)for(M h=d.all^p;h;h&=h-1)child[ix(h)]|=p;
        sort(child,child+e);M prev=0;
        for(int j=0;j<e;j++)if(child[j]!=prev){prev=child[j];insert(d.unpack(prev),t);}
    }
    cout<<"abstract matching-covered simple support counts by edges:";
    for(int e=5;e<=24;e++)cout<<" "<<e<<":"<<layer[e].size();cout<<endl;
    unordered_map<U,U>().swap(cache);
}
int K,N,T[35];U full,reps,img[6][5][128];
bool ok(int l,int c){return l%2?c<=l/2:K-c<=l/2;}
void tables(int k){
    K=k;N=0;reps=0;int got=0;
    for(int x=0;x<(1<<(2*k+1));x++)if(pc(x)==k){
        int c=pc(x&((1<<k)-1));T[N]=x;
        if(!(got>>c&1))got|=1<<c,reps|=1ull<<N;N++;}
    full=(1ull<<N)-1;
    for(int l=0;l<2*k;l++)for(int j=0;j<5;j++)for(int m=1;m<128;m++){
        int i=j*7+ix(m);U z=img[l][j][m&(m-1)];
        if(i<N)for(int h=0;h<N;h++)if(ok(l,pc(T[i]&T[h])))z|=1ull<<h;
        img[l][j][m]=z;
    }
}
U image(int l,U d){auto w=img[l];return w[0][d&127]|w[1][d>>7&127]|
    w[2][d>>14&127]|w[3][d>>21&127]|w[4][d>>28];}
struct Stats{U rows=0,un=0,bank=0,fail=0;int cores=0;};
struct Run:Match{
    int g,ord[10],pos[10],r[10],to[24],u[24],v[24],nv=0;
    vector<int> out[10];vector<pair<M,int>> tests;vector<Row> hard;
    Row x{};Stats& st;U support;int tid;
    Run(Rep rep,int weight,Stats&s):Match(rep.first),g(weight),st(s),support(rep.first),tid(rep.second){
        int seen=0;for(int i=0;i<10;i++){
            int p=-1,score=10000;
            for(int h=0;h<10;h++)if(!(seen>>h&1)){
                int k=0;for(M m=inc[h];m;m&=m-1){int j=ix(m);k+=!(seen>>(h^a[j]^b[j])&1);}
                int t=k*32-pc(inc[h]);if(t<score)score=t,p=h;
            }
            ord[i]=p;pos[p]=i;seen|=1<<p;r[p]=g-pc(inc[p]);if(r[p]<0)return;
        }
        for(int j=0;j<n;j++){int p=a[j],q=b[j];if(pos[p]>pos[q])swap(p,q);
            out[pos[p]].push_back(j);to[j]=q;}
        auto vc=[&](int s,M m,int k){
            for(int t=s;t;t=(t-1)&s)if(pc(t)==k){
                M hit=0;for(int z=t;z;z&=z-1)hit|=inc[ix(z)];
                if(!(m&~hit))return true;
            }return false;
        };
        for(int s=0;s<1024;s++){
            int k=pc(s);if(k!=3&&(k!=5||!(s&1)))continue;
            M m=0,h=0;for(int i=0;i<n;i++){
                int z=((s>>a[i])&1)+((s>>b[i])&1);
                if(z==2)m|=1u<<i;if(!z)h|=1u<<i;}
            if(vc(s,m,k/2)||(k==5&&vc(1023^s,h,2)))continue;
            if(k==5&&pc(m)>pc(h))m=h;tests.emplace_back(m,k/2);
        }
        gen(0,0,r[ord[0]],0);
        if(hard.empty())return;
        int ds[16];iota(ds,ds+16,0);
        auto root=[&](int i){while(i!=ds[i])i=ds[i];return i;};
        auto tr=tris[tid];int eu[45],ev[45];fill(eu,eu+45,-1);fill(ev,ev+45,-1);
        for(int i=0;i<16;i++)for(int t=tr[i];t;t&=t-1){
            int z=tr[i]^(t&-t),j=eid[ix(z)][ix(z&(z-1))];
            if(eu[j]<0)eu[j]=i;else ev[j]=i;
        }
        for(int j=0;j<45;j++)if(eu[j]>=0&&!(support>>j&1))ds[root(eu[j])]=root(ev[j]);
        int num[16];fill(num,num+16,-1);for(int i=0;i<16;i++)if(num[root(i)]<0)num[root(i)]=nv++;
        for(int j=0;j<n;j++)u[j]=num[root(eu[id[j]])],v[j]=num[root(ev[id[j]])];
        cover();
    }
    void gen(int i,int h,int left,M dbl){
        if(i==10){
            pair<M,int> need[246];int nn=0;
            for(auto [m,k]:tests){
                int slack=g*k;for(M z=m;z;z&=z-1)slack-=x[ix(z)];
                if(slack<0)return;if(slack<2*k)need[nn++]={m,k-slack/2};
            }
            st.rows++;
            for(M p:pm)if(!(p&~dbl)){
                int j=0;while(j<nn&&pc(need[j].first&p)>=need[j].second)j++;
                if(j==nn)return;
            }
            st.un++;hard.push_back(x);return;
        }
        if(h==int(out[i].size())){
            if(!left)gen(i+1,0,i==9?0:r[ord[i+1]],dbl);return;
        }
        int j=out[i][h],p=to[j],hi=min(left,r[p]),lo=h+1==int(out[i].size())?left:0;
        for(int l=lo;l<=hi;l++){x[j]=l+1;r[p]-=l;gen(i,h+1,left-l,dbl|(M(l>0)<<j));r[p]+=l;}
    }
    vector<pair<int,int>> adj[16];int sol[16];
    bool search(array<U,16>d,M q){
        while(q){int p=ix(q);q&=q-1;
            for(auto [t,l]:adj[p]){
                U z=d[t]&image(l,d[p]);if(!z)return false;
                if(z!=d[t])d[t]=z,q|=1u<<t;
            }
        }
        int p=-1,score=10000;
        for(int i=0;i<nv;i++)if(pc(d[i])>1){
            int t=64*pc(d[i])-int(adj[i].size());if(t<score)score=t,p=i;}
        if(p<0){for(int i=0;i<nv;i++)sol[i]=T[ix(d[i])];return true;}
        for(U m=d[p];m;m&=m-1){d[p]=m&-m;if(search(d,1u<<p))return true;}
        return false;
    }
    bool color(const Row&l){
        for(int i=0;i<nv;i++)adj[i].clear();int pv=-1;
        for(int i=0;i<n;i++){
            int p=u[i],q=v[i];if(p==q){if(!ok(l[i],K))return false;continue;}
            if(l[i]>=2*K)continue;
            if(pv<0||l[i]<l[pv])pv=i;
            adj[p].push_back({q,l[i]});adj[q].push_back({p,l[i]});
        }
        array<U,16>d;d.fill(full);M q=0;
        if(pv>=0){d[u[pv]]=1;d[v[pv]]=reps;q=(1u<<u[pv])|(1u<<v[pv]);}
        return search(d,q);
    }
    void cover(){
        int nr=hard.size(),nw=(nr+63)/64;vector<U> allow(n*4*nw),left(nw,~0ull);
        if(nr%64)left.back()=(1ull<<(nr%64))-1;
        for(int i=0;i<nr;i++)for(int j=0;j<n;j++)for(int c=0;c<=K;c++)
            if(ok(hard[i][j],c))allow[(4*j+c)*nw+(i>>6)]|=1ull<<(i%64);
        for(int w=0;w<nw;w++)while(left[w]){
            int i=64*w+ix(left[w]);auto &l=hard[i];
            if(!color(l)){
                if(!st.fail){cout<<"TRIPLE/PAIR FAIL g="<<g<<" weighted dual:";
                    for(int j=0;j<n;j++)cout<<" ("<<a[j]<<","<<b[j]<<","<<int(l[j])<<")";
                    cout<<endl;}
                st.fail++;left[w]&=left[w]-1;continue;
            }
            int off[24];for(int j=0;j<n;j++){
                int c=pc(sol[u[j]]&sol[v[j]]);if(!ok(l[j],c)||pc(sol[u[j]])!=K||pc(sol[v[j]])!=K)abort();
                off[j]=(4*j+c)*nw;
            }
            for(int h=w;h<nw;h++){U m=left[h];for(int j=0;j<n&&m;j++)m&=allow[off[j]+h];left[h]&=~m;}
            if(left[w]&(1ull<<(i%64)))abort();st.bank++;
        }
    }
};
int main(){
    auto start=chrono::steady_clock::now();catalog();
    for(int g:{7,9}){
        tables((g-3)/2);Stats s;
        for(int e=5;e<=24;e++){
            int i=0;for(auto kv:layer[e]){
                Run r(kv.second,g,s);s.cores++;i++;
                if((i%32)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>249){
                    cout<<"partial g="<<g<<" edge layer "<<e<<" "<<i<<"/"<<layer[e].size()
                    <<" cumulative supports/rows/unpeelable/certificates/fails "<<s.cores<<" "<<s.rows
                    <<" "<<s.un<<" "<<s.bank<<" "<<s.fail<<endl;return 0;}
            }
            if(e>=14||e==5)cout<<"g="<<g<<" through e="<<e<<" cumulative supports/rows/unpeelable/certificates/fails "
                <<s.cores<<" "<<s.rows<<" "<<s.un<<" "<<s.bank<<" "<<s.fail<<endl;
        }
        if(s.fail)return 0;
    }
}
'''
with TemporaryDirectory(prefix="abstract9_",dir=".") as d:
    p=Path(d).resolve()
    (p/"a.cpp").write_text(src)
    q=subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17","a.cpp","-o","a"],
                     cwd=p,capture_output=True,text=True)
    assert q.returncode==0,q.stderr
    subprocess.run([str(p/"a")],cwd=p,timeout=275,check=True)
```
