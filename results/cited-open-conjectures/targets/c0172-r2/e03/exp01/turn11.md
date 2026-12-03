```python
import pathlib, subprocess, tempfile

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t; using C=unsigned char;
constexpr int K=16;
U b(int i){return U(1)<<i;} L B(int i){return L(1)<<i;}
int pc(U t){return __builtin_popcount(t);} int pos(U t){return __builtin_ctz(t);}
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}

struct Key{L a=0,b=0;bool operator==(const Key& k)const{return a==k.a&&b==k.b;}};
struct Hash{size_t operator()(const Key& k)const{
    L t=k.a^(k.b*0x9e3779b97f4a7c15ULL);
    t=(t^(t>>30))*0xbf58476d1ce4e5b9ULL;
    t=(t^(t>>27))*0x94d049bb133111ebULL;return t^(t>>31);
}};
struct Rot{
    int n=0; C d[K]{},a[K][K]{};
    int ix(int u,int v)const{int j=0;while(j<d[u]&&a[u][j]!=v)j++;assert(j<d[u]);return j;}
    void push(int u,int v){a[u][d[u]++]=v;}
    void insert(int u,int j,int v){memmove(a[u]+j+1,a[u]+j,d[u]-j);a[u][j]=v;d[u]++;}
    Key key(int root=-1)const{
        int md=root<0?*min_element(d,d+n):d[root],mv=K;
        for(int u=0;u<n;u++)if(d[u]==md&&(root<0||root==u))
            for(int j=0;j<md;j++)mv=min(mv,int(d[a[u][j]]));
        C best[7*K];int len=0;
        for(int u=0;u<n;u++)if(d[u]==md&&(root<0||root==u))
            for(int j=0;j<md;j++)if(d[a[u][j]]==mv)for(int sign:{1,-1}){
                C id[K],vs[K],ixs[K],word[7*K];
                memset(id,255,n);vs[0]=u;ixs[0]=j;id[u]=0;
                int tail=1,p=0;
                for(int l=0;l<tail;l++){
                    int x=vs[l],i=ixs[l];word[p++]=d[x];
                    for(int t=0;t<d[x];t++){
                        int y=a[x][i];
                        if(id[y]==255){id[y]=tail;vs[tail]=y;ixs[tail++]=ix(y,x);}
                        word[p++]=id[y];i+=sign;if(i<0)i=d[x]-1;if(i==d[x])i=0;
                    }
                }
                assert(tail==n);
                if(!len||memcmp(word,best,p)<0){len=p;memcpy(best,word,p);}
            }
        // Keep the entire canonical upper-triangular adjacency matrix.
        // Spherical simple triangulations have a unique embedding up to reversal.
        Key k;int p=0;
        for(int u=0;u<n;u++){
            int d0=best[p++];for(int j=0;j<d0;j++){
                int v=best[p++];if(v<=u)continue;
                int i=v*(v-1)/2+u;if(i<64)k.a|=B(i);else k.b|=B(i-64);
            }
        }
        assert(p==len);return k;
    }
};
template<class Emit> void split(const Rot& r,Emit emit){
    int w=r.n;
    for(int u=0;u<w;u++)for(int i=0;i<r.d[u];i++)for(int j=i+1;j<r.d[u];j++){
        int a=r.a[u][i],z=r.a[u][j],md=min(j-i+2,r.d[u]-(j-i)+2);bool ok=true;
        for(int x=0;x<w;x++)if(x!=u&&r.d[x]+(x==z||x==a)<md){ok=false;break;}
        if(!ok)continue;
        Rot t=r;t.n++;t.d[u]=0;t.push(u,a);t.push(u,w);t.push(u,z);
        for(int l=j+1;l<r.d[u];l++)t.push(u,r.a[u][l]);
        for(int l=0;l<i;l++)t.push(u,r.a[u][l]);
        for(int l=i;l<=j;l++)t.push(w,r.a[u][l]);t.push(w,u);
        for(int l=i+1;l<j;l++){int y=r.a[u][l];t.a[y][r.ix(y,u)]=w;}
        t.insert(a,r.ix(a,u),w);t.insert(z,r.ix(z,u)+1,w);
        emit(t);
    }
}
struct Bool{
    vector<pair<L,L>> cls;L faces;
    bool solve(L yes,L no,L& model)const{
        for(;;){
            bool changed=false;L cand=0;int width=100;
            for(auto [p,q]:cls){
                if((p&yes)||(q&no))continue;
                L avail=(p|q)&~(yes|no);if(!avail)return false;
                if(!(avail&(avail-1))){if(p&avail)yes|=avail;else no|=avail;changed=true;}
                else{int k=__builtin_popcountll(avail);if(k<width){cand=avail;width=k;}}
            }
            if(changed)continue;
            if(!cand){model=yes;return true;}
            L z=cand&(-cand);
            if(faces&z)return solve(yes,no|z,model)||solve(yes|z,no,model);
            return solve(yes|z,no,model)||solve(yes,no|z,model);
        }
    }
};
struct Disk{
    int n,h=0,nr; U N[K]{},F[2*K],inc[K]{},H,V,neq[K],row[K],col[4];
    int weight[K];
    void clique(U a){for(U t=a;t;t&=t-1){int v=pos(t);neq[v]|=a^b(v);}}
    bool dfs(array<U,4> d){
        U fixed[4];
        for(;;){
            auto old=d;
            for(int k=0;k<4;k++){
                fixed[k]=d[k]&~(d[k^1]|d[k^2]|d[k^3]);
                for(U q=fixed[k];q;q&=q-1)d[k]&=~neq[pos(q)];
            }
            if((d[0]|d[1]|d[2]|d[3])!=V)return false;
            for(int i=0;i<nr;i++)for(int k=0;k<3;k++)for(int l=k+1;l<4;l++){
                U z=row[i]&(d[k]|d[l]);if(!z)return false;
                if(!(z&(z-1)))for(int j=0;j<4;j++)if(j!=k&&j!=l)d[j]&=~z;
            }
            if(d==old)break;
        }
        U unf=V&~(fixed[0]|fixed[1]|fixed[2]|fixed[3]);
        if(!unf){copy(fixed,fixed+4,col);return true;}
        int best=-1,score=-1000;
        for(U t=unf;t;t&=t-1){
            int x=pos(t),w=weight[x];
            for(int k=0;k<4;k++)w-=100*bool(b(x)&d[k]);
            if(w>score){best=x;score=w;}
        }
        int order[4],cost[4],cnt=0;
        for(int k=0;k<4;k++)if(d[k]&b(best)){
            bool same=false;for(int j=0;j<k;j++)if(d[j]==d[k])same=true;
            if(same)continue;
            int w=pc(N[best]&fixed[k])*32+pc(fixed[k]),j=cnt++;
            while(j&&w<cost[j-1]){order[j]=order[j-1];cost[j]=cost[j-1];j--;}
            order[j]=k;cost[j]=w;
        }
        for(int i=0;i<cnt;i++){
            int k=order[i];auto nd=d;for(int j=0;j<4;j++)if(j!=k)nd[j]&=~b(best);
            if(dfs(nd))return true;
        }
        return false;
    }
    bool paint(U pass,U rainbow){
        nr=0;fill(neq,neq+n,0);fill(weight,weight+n,0);
        if(rainbow==H)copy(N,N+n,neq);else for(U t=rainbow;t;t&=t-1)clique(F[pos(t)]);
        for(U t=pass;t;t&=t-1){U a=N[pos(t)];if(pc(a)<=3)clique(a);}
        for(U t=pass;t;t&=t-1){
            U a=N[pos(t)];if(pc(a)<=3)continue;
            bool tri=false;
            for(U q=a;q&&!tri;q&=q-1){U ns=neq[pos(q)]&a;
                for(U j=ns;j;j&=j-1)if(neq[pos(j)]&ns){tri=true;break;}
            }
            if(!tri){row[nr++]=a;for(U q=a;q;q&=q-1)weight[pos(q)]++;}
        }
        for(int v=0;v<n;v++)weight[v]+=2*pc(neq[v]);
        return dfs({V,V,V,V});
    }
    U seen(U row0)const{U s=0;for(int k=0;k<4;k++)if(row0&col[k])s|=b(k);return s;}
    L block()const{
        L out=0;for(int v=0;v<n;v++)if(pc(seen(N[v]))<min(3,pc(N[v])))out|=B(h+v);
        for(int j=0;j<h;j++)if(pc(seen(F[j]))<3)out|=B(j);
        return out;
    }
    void verify(U m)const{
        L c[4]={col[0],col[1],col[2],col[3]},adj[64]{};
        int num=n;for(int v=0;v<n;v++)adj[v]=N[v];
        for(U t=m;t;t&=t-1){
            U f=F[pos(t)],s=seen(f);assert(pc(s)==3);
            int g=num++;c[pos(15^s)]|=B(g);adj[g]=f;
            for(U q=f;q;q&=q-1)adj[pos(q)]|=B(g);
        }
        for(int v=0;v<num;v++){
            int size=0;for(int k=0;k<4;k++)size+=bool(adj[v]&c[k]);
            assert(size>=min(3,__builtin_popcountll(adj[v])));
        }
    }
    int cover(const Rot& r,int deleted){
        V=b(n)-1;H=b(h)-1;
        if(paint(V,H)){assert(block()==0);verify(0);verify(H);return 1;}
        Bool mark;mark.faces=H;mark.cls.reserve(120);
        for(int v=0;v<n;v++){
            L u=B(h+v);mark.cls.emplace_back(u|inc[v],0);
            for(U t=inc[v];t;t&=t-1)mark.cls.emplace_back(0,u|B(pos(t)));
        }
        int steps=0;L model;
        while(mark.solve(0,0,model)){
            U m=model&H,untouched=model>>h;
            bool ok=(untouched!=V&&paint(untouched,H))||(m!=H&&paint(V,m));
            if(!ok&&m!=H&&untouched!=V)ok=paint(untouched,m);
            if(!ok){
                cout<<"CANDIDATE rooted_sphere=[";
                for(int v=0;v<r.n;v++){
                    if(v)cout<<",";cout<<"[";
                    for(int j=0;j<r.d[v];j++)cout<<(j?",":"")<<int(r.a[v][j]);
                    cout<<"]";
                }
                cout<<"] deleted="<<deleted<<" marked_triangles_in_compressed_labels=[";
                for(U t=m;t;t&=t-1){cout<<"(";for(U f=F[pos(t)];f;f&=f-1)cout<<pos(f)<<",";cout<<")";}
                cout<<"]"<<endl;exit(0);
            }
            verify(m);L z=block();assert(!(z&model));mark.cls.emplace_back(z,0);steps++;
        }
        return steps;
    }
};
struct Stats{L disks=0,masks=0,univ=0,covers=0,adj=0,adjuni=0;int mx=0;};
void test(const Rot& r,Stats& st){
    int n=r.n-1,h=0;U faces[2*K];L sig[K]{};
    for(int u=0;u<=n;u++){
        C ds[K];
        for(int j=0;j<r.d[u];j++){
            int v=r.a[u][j],w=r.a[u][(j+1)%r.d[u]];ds[j]=r.d[v];
            assert(r.a[v][(r.ix(v,w)+1)%r.d[v]]==u);
            if(u<min(v,w))faces[h++]=b(u)|b(v)|b(w);
        }
        sort(ds,ds+r.d[u]);for(int j=0;j<r.d[u];j++)sig[u]=(sig[u]<<4)|ds[j];
    }
    assert(h==2*n-2);Key rooted[K];int nk=0;
    for(int x=0;x<=n;x++){
        bool tie=false;for(int y=0;y<=n;y++)if(y!=x&&sig[x]==sig[y])tie=true;
        if(tie){Key key=r.key(x);if(find(rooted,rooted+nk,key)!=rooted+nk)continue;rooted[nk++]=key;}
        auto shrink=[&](U t){return (t&(b(x)-1))|((t>>(x+1))<<x);};
        Disk g;g.n=n;
        for(int v=0;v<=n;v++)if(v!=x){
            U t=0;for(int j=0;j<r.d[v];j++)t|=b(r.a[v][j]);g.N[v-(v>x)]=shrink(t);
        }
        for(int j=0;j<h;j++)if(!(faces[j]&b(x))){
            U f=shrink(faces[j]);for(U t=f;t;t&=t-1)g.inc[pos(t)]|=b(g.h);
            g.F[g.h++]=f;
        }
        assert(g.h==h-r.d[x]);int s=g.cover(r,x);
        st.disks++;st.masks+=B(g.h);st.univ+=s==1;st.covers+=s;st.mx=max(st.mx,s);
        for(int j=0;j<r.d[x];j++)if(r.d[r.a[x][j]]==4&&r.d[r.a[x][(j+1)%r.d[x]]]==4){
            st.adj++;st.adjuni+=s==1;break;
        }
    }
}
void line(int n,size_t p,const Stats& s){
    cout<<"core "<<n<<" spheres "<<p<<" disks "<<s.disks<<" markings "<<s.masks
        <<" universal "<<s.univ<<" witnesses "<<s.covers<<" max "<<s.mx
        <<" adj3 "<<s.adj<<" adj3_universal "<<s.adjuni<<" seconds "<<sec()<<endl;
}
int main(){
    int init[4][3]={{1,2,3},{0,3,2},{0,1,3},{0,2,1}};
    Rot k;k.n=4;for(int u=0;u<4;u++)for(int v:init[u])k.push(u,v);
    int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722,2406841};
    vector<Rot> S={k};
    for(int ord=5;ord<=15;ord++){
        unordered_set<Key,Hash> seen;seen.reserve(known[ord]);
        vector<Rot> next;if(ord<15)next.reserve(known[ord]);Stats st;
        for(const Rot& r:S)split(r,[&](const Rot& child){
            if(!seen.insert(child.key()).second)return;
            if(ord<15)next.push_back(child);
            if(ord==11||ord==15)test(child,st);
            if(ord==15&&seen.size()%10000==0){
                if(seen.size()%400000==0)line(14,seen.size(),st);
                if(sec()>274){cout<<"PARTIAL ";line(14,seen.size(),st);exit(0);}
            }
        });
        assert(seen.size()==known[ord]);
        if(ord==11){assert(st.disks==12633&&st.masks==178060288&&st.univ==11025);line(10,seen.size(),st);}
        if(ord==15){cout<<"COMPLETE ";line(14,seen.size(),st);}
        S.swap(next);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="guard14-",dir=".") as d:
    p=pathlib.Path(d).resolve()
    (p/"s.cpp").write_text(cpp,encoding="ascii")
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True,timeout=281)
```
