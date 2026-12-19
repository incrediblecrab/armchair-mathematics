```python
import pathlib, subprocess, tempfile

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using S=unsigned char;
constexpr int K=16;
U b(int v){return 1u<<v;}
L B(int v){return 1ull<<v;}
int pc(U t){return __builtin_popcount(t);}
int pos(U t){return __builtin_ctz(t);}
int lp(L t){return __builtin_ctzll(t);}
auto begin_time=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-begin_time).count();}

struct Rot{
    int n=0;
    S d[K]{},a[K][K]{};
    int at(int x,int y)const{int j=0;while(j<d[x]&&a[x][j]!=y)j++;assert(j<d[x]);return j;}
    void push(int v,int x){a[v][d[v]++]=x;}
    void insert(int x,int j,int y){
        for(int i=d[x];i>j;i--)a[x][i]=a[x][i-1];
        a[x][j]=y;d[x]++;
    }
    string key(int root=-1)const{
        int md=root<0?*min_element(d,d+n):d[root],mv=K;
        for(int u=0;u<n;u++)if(d[u]==md&&(root<0||root==u))
            for(int j=0;j<md;j++)mv=min(mv,int(d[a[u][j]]));
        char best[7*K];int len=0;
        for(int u=0;u<n;u++)if(d[u]==md&&(root<0||root==u))
            for(int h=0;h<md;h++)if(d[a[u][h]]==mv)for(int sign:{1,-1}){
                char out[7*K];int p=0;S id[K],vs[K],ix[K];fill(id,id+n,255);
                vs[0]=u;ix[0]=h;id[u]=0;int tail=1;
                for(int l=0;l<tail;l++){
                    int x=vs[l],j=ix[l];out[p++]=d[x];
                    for(int t=0;t<d[x];t++){
                        int y=a[x][j];if(id[y]==255){id[y]=tail;vs[tail]=y;ix[tail++]=at(y,x);}
                        out[p++]=id[y];j+=sign;if(j<0)j=d[x]-1;if(j==d[x])j=0;
                    }
                }
                assert(tail==n);
                if(!len||lexicographical_compare(out,out+p,best,best+len)){
                    len=p;copy(out,out+p,best);
                }
            }
        return string(best,best+len);
    }
    static Rot decode(const string& code){
        Rot r;int p=0;
        while(p<(int)code.size()){
            int u=r.n++,d=code[p++];for(int j=0;j<d;j++)r.push(u,code[p++]);
        }
        return r;
    }
};
vector<string> grow(const vector<string>& spheres){
    unordered_set<string> found;found.reserve(7*spheres.size());
    for(const auto& code:spheres){
        Rot r=Rot::decode(code);int w=r.n;
        for(int u=0;u<w;u++)for(int i=0;i<r.d[u];i++)for(int j=i+1;j<r.d[u];j++){
            int a=r.a[u][i],z=r.a[u][j],md=min(j-i+2,r.d[u]-(j-i)+2);
            bool ok=true;
            for(int x=0;x<w;x++)if(x!=u&&r.d[x]+(x==a||x==z)<md){ok=false;break;}
            if(!ok)continue;
            Rot t=r;t.n++;t.d[u]=0;t.push(u,a);t.push(u,w);t.push(u,z);
            for(int l=j+1;l<r.d[u];l++)t.push(u,r.a[u][l]);
            for(int l=0;l<i;l++)t.push(u,r.a[u][l]);
            for(int l=i;l<=j;l++)t.push(w,r.a[u][l]);t.push(w,u);
            for(int l=i+1;l<j;l++){int y=r.a[u][l];t.a[y][r.at(y,u)]=w;}
            t.insert(a,r.at(a,u),w);t.insert(z,r.at(z,u)+1,w);
            found.insert(t.key());
        }
    }
    vector<string> keys(found.begin(),found.end());sort(keys.begin(),keys.end());return keys;
}
struct Mark{
    vector<pair<L,L>> clauses;
    L faces;
    bool solve(L y,L n,L& model)const{
        for(;;){
            bool changed=false;L cand=0;int size=100;
            for(auto [p,q]:clauses){
                if((p&y)||(q&n))continue;
                L avail=(p|q)&~(y|n);if(!avail)return false;
                if(!(avail&(avail-1))){
                    if(p&avail)y|=avail;else n|=avail;changed=true;
                }else{int s=__builtin_popcountll(avail);if(s<size){cand=avail;size=s;}}
            }
            if(changed)continue;
            if(!cand){model=y;return true;}
            L z=cand&(-cand);
            if(faces&z)return solve(y,n|z,model)||solve(y|z,n,model);
            return solve(y|z,n,model)||solve(y,n|z,model);
        }
    }
};
struct Disk{
    int n,h;
    U N[K]{},F[2*K]{},inc[K]{},H,V;
    U ne[K],constraints[K],nr,priority[K],c[4];
    void clique(U a){for(U t=a;t;t&=t-1){int v=pos(t);ne[v]|=a^b(v);}}
    bool dfs(array<U,4> d){
        U fixed[4];
        for(;;){
            auto old=d;
            for(int k=0;k<4;k++){
                fixed[k]=d[k]&~(d[k^1]|d[k^2]|d[k^3]);
                for(U z=fixed[k];z;z&=z-1)d[k]&=~ne[pos(z)];
            }
            if((d[0]|d[1]|d[2]|d[3])!=V)return false;
            for(int i=0;i<(int)nr;i++)for(int k=0;k<3;k++)for(int l=k+1;l<4;l++){
                U z=constraints[i]&(d[k]|d[l]);if(!z)return false;
                if(!(z&(z-1)))for(int j=0;j<4;j++)if(j!=k&&j!=l)d[j]&=~z;
            }
            if(old==d)break;
        }
        U unf=V&~(fixed[0]|fixed[1]|fixed[2]|fixed[3]);
        if(!unf){copy(fixed,fixed+4,c);return true;}
        int v=-1,score=-1000;
        for(U t=unf;t;t&=t-1){
            int x=pos(t),w=priority[x];
            for(int k=0;k<4;k++)w-=100*bool(b(x)&d[k]);
            if(w>score){v=x;score=w;}
        }
        int order[4],wgt[4],cnt=0;
        for(int k=0;k<4;k++)if(d[k]&b(v)){
            bool same=false;for(int l=0;l<k;l++)if(d[l]==d[k])same=true;
            if(!same){
                int w=pc(N[v]&fixed[k])*32+pc(fixed[k]),j=cnt++;
                while(j>0&&w<wgt[j-1]){order[j]=order[j-1];wgt[j]=wgt[j-1];j--;}
                order[j]=k;wgt[j]=w;
            }
        }
        for(int i=0;i<cnt;i++){
            int k=order[i];auto nd=d;for(int j=0;j<4;j++)if(j!=k)nd[j]&=~b(v);
            if(dfs(nd))return true;
        }
        return false;
    }
    bool paint(U pass,U rainbow){
        nr=0;fill(ne,ne+n,0);fill(priority,priority+n,0);
        if(rainbow==H)copy(N,N+n,ne);else for(U t=rainbow;t;t&=t-1)clique(F[pos(t)]);
        for(U t=pass;t;t&=t-1){U a=N[pos(t)];if(pc(a)<=3)clique(a);}
        for(U t=pass;t;t&=t-1){
            U a=N[pos(t)];if(pc(a)<=3)continue;
            bool tri=false;
            for(U q=a;q&&!tri;q&=q-1){U nb=ne[pos(q)]&a;
                for(U j=nb;j;j&=j-1)if(ne[pos(j)]&nb){tri=true;break;}
            }
            if(!tri){constraints[nr++]=a;for(U q=a;q;q&=q-1)priority[pos(q)]++;}
        }
        for(int i=0;i<n;i++)priority[i]+=2*pc(ne[i]);
        return dfs({V,V,V,V});
    }
    U seen(U row)const{
        U colors=0;for(int k=0;k<4;k++)if(c[k]&row)colors|=b(k);return colors;
    }
    pair<U,U> failures()const{
        U bad=0,non=0;
        for(int v=0;v<n;v++)if(pc(seen(N[v]))<min(3,pc(N[v])))bad|=b(v);
        for(int j=0;j<h;j++)if(pc(seen(F[j]))<3)non|=b(j);
        return {bad,non};
    }
    void verify(U m)const{
        L full[4]={c[0],c[1],c[2],c[3]},adj[64]{};
        assert(!(m&~H));
        for(int v=0;v<n;v++)adj[v]=N[v];
        int num=n;
        for(U z=m;z;z&=z-1){
            U t=F[pos(z)],s=seen(t);assert(pc(s)==3);
            int g=num++;full[pos(15^s)]|=B(g);adj[g]=t;
            for(U q=t;q;q&=q-1)adj[pos(q)]|=B(g);
        }
        for(int v=0;v<num;v++){
            int size=0;for(int k=0;k<4;k++)size+=bool(adj[v]&full[k]);
            assert(size>=min(3,__builtin_popcountll(adj[v])));
        }
    }
    int cover(const Rot& r,int deleted){
        V=b(n)-1;H=b(h)-1;
        if(paint(V,H)){
            assert(failures()==make_pair(U(0),U(0)));verify(0);verify(H);return 1;
        }
        Mark mark;mark.faces=H;mark.clauses.reserve(120);
        for(int v=0;v<n;v++){
            L u=B(h+v);mark.clauses.emplace_back(u|inc[v],0);
            for(U t=inc[v];t;t&=t-1)mark.clauses.emplace_back(0,u|B(pos(t)));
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
                for(U t=m;t;t&=t-1){U f=F[pos(t)];cout<<"(";for(;f;f&=f-1)cout<<pos(f)<<",";cout<<")";}
                cout<<"]"<<endl;exit(0);
            }
            auto [bad,non]=failures();
            verify(m);
            L block=(L(bad)<<h)|non;assert(!(block&model));mark.clauses.emplace_back(block,0);
            steps++;
        }
        return steps;
    }
};
struct Stats{long long disks=0,masks=0,univ=0,proofs=0,adj=0,adjuni=0;int mx=0;};
void test(const Rot& r,Stats& st){
    int n=r.n-1;U fs[2*K];int h=0;
    for(int u=0;u<=n;u++)for(int j=0;j<r.d[u];j++){
        int v=r.a[u][j],w=r.a[u][(j+1)%r.d[u]];
        assert(r.a[v][(r.at(v,w)+1)%r.d[v]]==u);
        if(u<min(v,w))fs[h++]=b(u)|b(v)|b(w);
    }
    assert(h==2*n-2);
    // A degree and the multiset of link degrees are invariant under every
    // rooted isomorphism. Only a tie needs the full canonical embedding code.
    L sig[K]{};
    for(int u=0;u<=n;u++){
        S ds[K];for(int j=0;j<r.d[u];j++)ds[j]=r.d[r.a[u][j]];
        sort(ds,ds+r.d[u]);for(int j=0;j<r.d[u];j++)sig[u]=(sig[u]<<4)|ds[j];
    }
    set<string> tied;
    for(int x=0;x<=n;x++){
        bool tie=false;for(int y=0;y<=n;y++)if(y!=x&&sig[x]==sig[y])tie=true;
        if(tie&&!tied.insert(r.key(x)).second)continue;
        Disk g;g.n=n;g.h=0;
        auto shrink=[&](U t){return (t&(b(x)-1))|((t>>(x+1))<<x);};
        for(int v=0;v<=n;v++)if(v!=x){
            U t=0;for(int j=0;j<r.d[v];j++)t|=b(r.a[v][j]);g.N[v-(v>x)]=shrink(t);
        }
        for(int j=0;j<h;j++)if(!(fs[j]&b(x))){
            U f=shrink(fs[j]);for(U t=f;t;t&=t-1)g.inc[pos(t)]|=b(g.h);
            g.F[g.h++]=f;
        }
        assert(g.h==h-r.d[x]);int s=g.cover(r,x);
        st.disks++;st.masks+=B(g.h);st.univ+=s==1;st.proofs+=s;st.mx=max(st.mx,s);
        for(int j=0;j<r.d[x];j++)if(r.d[r.a[x][j]]==4&&r.d[r.a[x][(j+1)%r.d[x]]]==4){
            st.adj++;st.adjuni+=s==1;break;
        }
    }
}
void line(int n,int p,const Stats& s){
    cout<<"core "<<n<<" spheres_done "<<p<<" disks "<<s.disks<<" markings "<<s.masks
        <<" universal "<<s.univ<<" witnesses "<<s.proofs<<" max "<<s.mx
        <<" adj3 "<<s.adj<<" adj3_universal "<<s.adjuni<<" seconds "<<sec()<<endl;
}
int main(){
    Rot k;k.n=4;int init[4][3]={{1,2,3},{0,3,2},{0,1,3},{0,2,1}};
    for(int v=0;v<4;v++)for(int w:init[v])k.push(v,w);
    vector<string> keys={k.key()};int known[]={1,1,2,5,14,50,233,1249,7595,49566,339722};
    for(int n=3;n<=13;n++){
        assert(keys.size()==known[n-3]);
        if(n==10||n==13){
            Stats st;int p=0;
            for(const auto& code:keys){
                if(p%1000==0&&sec()>273){cout<<"PARTIAL ";line(n,p,st);return 0;}
                test(Rot::decode(code),st);p++;
                if(n==13&&p%50000==0)line(n,p,st);
            }
            cout<<"COMPLETE ";line(n,p,st);
            if(n==10)assert(st.disks==12633&&st.univ==11025&&st.masks==178060288);
        }
        if(n<13){
            keys=grow(keys);
            if(n>=11)cout<<"generated sphere order "<<n+2<<" count "<<keys.size()<<" seconds "<<sec()<<endl;
        }
    }
}
'''
with tempfile.TemporaryDirectory(prefix="guard13-", dir=".") as d:
    p=pathlib.Path(d).resolve()
    (p/"search.cpp").write_text(cpp,encoding="ascii")
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p/"search.cpp"),"-o",str(p/"search")],check=True)
    subprocess.run([str(p/"search")],check=True,timeout=281)
```
