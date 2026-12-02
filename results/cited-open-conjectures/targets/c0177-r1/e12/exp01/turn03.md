```python
import subprocess, tempfile, time, importlib.util
from pathlib import Path
w=Path(tempfile.mkdtemp())
src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
using F=uint64_t;
int n;
int low(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
struct G{
    array<U,16>a{}; array<F,16>h{};
    void flip(int u,int v){a[u]^=1u<<v;a[v]^=1u<<u;}
    vector<pair<int,int>> edges()const{
        vector<pair<int,int>> e;
        for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(a[i]>>j&1)e.emplace_back(j,i);
        return e;
    }
    bool conn(int u=-1,int v=-1)const{
        U b=1,s=1;
        while(b){
            U t=0;
            for(;b;b&=b-1){int i=low(b);U p=a[i];
                if(i==u)p&=~(1u<<v);
                if(i==v)p&=~(1u<<u);
                t|=p;}
            b=t&~s;s|=b;
        }return pop(s)==n;
    }
    array<F,16> key(){
        for(int i=0;i<n;++i){
            array<int,16>d{},e{};d[i]=1;F z=0;
            for(int k=0;k<9;++k){for(int j=0;j<n;++j){U p=a[j];int l=low(p);p&=p-1;int m=low(p);p&=p-1;
                e[j]=d[l]+d[m]+d[low(p)];}d.swap(e);z=999983*z+d[i];}
            h[i]=z;
        }
        auto k=h;sort(k.begin(),k.begin()+n);return k;
    }
    string g6()const{
        string s(1,char(63+n));int b=0,k=0;
        for(int j=1;j<n;++j)for(int i=0;i<j;++i){
            b=2*b+((a[i]>>j)&1);if(++k==6){s+=char(b+63);b=k=0;}
        }if(k)s+=char((b<<(6-k))+63);return s;
    }
};
bool iso(const G&A,const G&B,U todo,array<U,16> p){
    if(!todo)return true;
    int u=-1,z=17;
    for(U q=todo;q;q&=q-1){int i=low(q),v=pop(p[i]);if(!v)return false;if(v<z)u=i,z=v;}
    todo^=1u<<u;
    for(U q=p[u];q;q&=q-1){int j=low(q);auto t=p;
        for(U r=todo;r;r&=r-1){int i=low(r);
            t[i]&=((A.a[u]>>i&1)?B.a[j]:~B.a[j])&~(1u<<j);}
        if(iso(A,B,todo,t))return true;
    }return false;
}
vector<G> expand(const vector<G>&old){
    vector<G> cur;map<array<F,16>,vector<int>> buckets;
    int x=n-2,y=n-1;
    for(auto &A:old){
        auto E=A.edges();
        for(int i=0;i<int(E.size());++i)for(int j=0;j<i;++j){
            auto [a,b]=E[i];auto [c,d]=E[j];G s=A;
            s.flip(a,b);s.flip(c,d);s.flip(x,y);
            for(auto t:{array<int,4>{a,b,c,d},{a,c,b,d},{a,d,b,c}}){
                if(t[0]==t[1]||t[2]==t[3])continue;
                G g=s;g.flip(x,t[0]);g.flip(x,t[1]);g.flip(y,t[2]);g.flip(y,t[3]);
                if(!g.conn())continue;
                auto &ids=buckets[g.key()];bool found=false;
                for(int id:ids){auto &h=cur[id];array<U,16> p{};
                    for(int v=0;v<n;++v)for(int z=0;z<n;++z)if(g.h[v]==h.h[z])p[v]|=1u<<z;
                    if(iso(g,h,(1u<<n)-1,p)){found=true;break;}}
                if(!found){ids.push_back(cur.size());cur.push_back(g);}
            }
        }
    }return cur;
}
vector<int> packs(const G&g,int r){
    U a[16]{};
    for(int i=0;i<n;++i){
        U b=1u<<i;
        for(int j=0;j<r;++j){U t=b;for(U p=b;p;p&=p-1)t|=g.a[low(p)];b=t;}a[i]=b;
    }
    vector<int> out;
    auto rec=[&](auto&&rec,U m,U taken)->void{
        out.push_back(taken);
        while(m){int i=low(m);m&=m-1;rec(rec,m&~a[i],taken|(1u<<i));}
    };rec(rec,(1u<<n)-1,0);return out;
}
vector<int> screen(const G&g){
    auto E=g.edges();int m=E.size(),k=0;
    int ds[16];iota(ds,ds+n,0);
    auto root=[&](int i){while(i!=ds[i])i=ds[i];return i;};
    array<int,16> tr{};int idx[16][16]{},H[24]{};
    for(int i=0;i<m;++i){
        auto [u,v]=E[i];idx[u][v]=idx[v][u]=i;
        if(root(u)!=root(v)){ds[root(u)]=root(v);tr[u]|=1<<v;tr[v]|=1<<u;}
        else H[i]=1<<k++;
    }
    auto path=[&](auto&&path,int u,int v,int par,int h)->bool{
        if(u==v)return true;
        for(U q=tr[u];q;q&=q-1){int z=low(q);if(z!=par &&path(path,z,v,u,h)){H[idx[u][z]]|=h;return true;}}
        return false;
    };
    for(int i=0;i<m;++i){auto [u,v]=E[i];if(!(tr[u]>>v&1)){bool b=path(path,u,v,-1,H[i]);assert(b);}}
    auto cs=packs(g,2),ds3=packs(g,3);
    vector<int> unions;
    for(U c:cs){U forbid=c;for(U q=c;q;q&=q-1)forbid|=g.a[low(q)];
        for(int d:ds3)if(!(d&forbid))unions.push_back(c|d);}
    sort(unions.begin(),unions.end(),[](int a,int b){return pop(a)!=pop(b)?pop(a)>pop(b):a<b;});
    unions.erase(unique(unions.begin(),unions.end()),unions.end());
    int seen[1024]{},count=0;
    for(U s:unions){
        int basis[10]{},gen[10]{},r=0;
        for(U q=s;q;q&=q-1){int u=low(q);
            for(U p=g.a[u];p;p&=p-1){int z=H[idx[u][low(p)]];while(z){int l=low(z);
                if(!basis[l]){gen[r++]=basis[l]=z;break;}z^=basis[l];}}
        }
        if(r==k)return {};
        int span[1024]{};
        for(int i=0;i<r;++i)for(int j=0;j<(1<<i);++j)span[j+(1<<i)]=span[j]^gen[i];
        for(int i=0;i<(1<<r);++i)if(!seen[span[i]]){seen[span[i]]=1;++count;}
        if(count==1<<k)return {};
    }
    vector<int> miss;for(int z=0;z<(1<<k);++z)if(!seen[z])miss.push_back(z);
    return miss;
}
int main(){
    vector<G> old(1);n=4;for(int i=0;i<n;i++)for(int j=0;j<i;j++)old[0].flip(i,j);
    for(n=6;n<=16;n+=2){
        old=expand(old);map<int,int> hist;int bl=0,worst=0;string hard;vector<int> synd;
        for(const auto&g:old){bool ok=true;for(auto [u,v]:g.edges())if(!g.conn(u,v)){ok=false;break;}if(!ok)continue;
            ++bl;if(n<14)continue;
            auto miss=screen(g);++hist[miss.size()];
            if((int)miss.size()>worst){worst=miss.size();hard=g.g6();synd=miss;}
        }
        cout<<"n "<<n<<" connected "<<old.size()<<" bridgeless "<<bl<<" missing syndrome histogram";
        for(auto [i,c]:hist)cout<<" "<<i<<":"<<c;
        cout<<"\nhardest "<<hard<<" missing";
        for(int i:synd)cout<<" "<<i;cout<<endl;
    }
}
'''
(w/'s.cpp').write_text(src)
p=subprocess.run(['g++','-std=c++17','-O3',str(w/'s.cpp'),'-o',str(w/'s')],capture_output=True,text=True)
assert p.returncode==0,p.stderr
t=time.monotonic()
subprocess.run([str(w/'s')],check=True)
print('seconds',round(time.monotonic()-t,2))
```
