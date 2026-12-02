```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using F=array<uint64_t,20>;
using C=array<int,20>;
U bit(int i){return U(1)<<i;}
int pop(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
struct G{
    int n=0;
    array<U,20>a{};
    void add(int i,int j){assert(i!=j&&!(a[i]&bit(j)));a[i]|=bit(j);a[j]|=bit(i);}
    void del(int i,int j){assert(a[i]&bit(j));a[i]^=bit(j);a[j]^=bit(i);}
    U next(U f)const{U s=0;for(;f;f&=f-1)s|=a[lo(f)];return s;}
    bool noncut(int x)const{
        U allow=(bit(n)-1)^bit(x),f=allow&-allow,seen=f;
        while(f){f=next(f)&allow&~seen;seen|=f;}
        return seen==allow;
    }
    F fp()const{
        F k{};
        for(int i=0;i<n;++i){
            U f=bit(i),s=f;uint64_t h=1;
            while(f){h=(h^pop(f))*1099511628211ULL;f=next(f)&~s;s|=f;}
            k[i]=h;
        }
        return k;
    }
    string text()const{
        string s;
        for(int i=0;i<n;++i)for(U t=a[i]&~(bit(i+1)-1);t;t&=t-1){
            s+=char('A'+i);s+=char('A'+lo(t));
        }
        return s;
    }
};
G sub(G g,int i,int j){int x=g.n++;g.del(i,j);g.add(i,x);g.add(j,x);return g;}
template<class K> int ranks(const K& k,int n,C& c){
    C ix;for(int i=0;i<n;++i)ix[i]=i;
    sort(ix.begin(),ix.begin()+n,[&](int i,int j){return k[i]<k[j];});
    int nc=1;c[ix[0]]=0;
    for(int j=1;j<n;++j){nc+=k[ix[j]]!=k[ix[j-1]];c[ix[j]]=nc-1;}
    return nc;
}
void rec(const G& g,C c,int nc,string& best){
    int n=g.n;
    while(nc<n){
        array<U,20> k;
        for(int i=0;i<n;++i){
            int p[3]={},l=0;
            for(U t=g.a[i];t;t&=t-1)p[l++]=c[lo(t)]+1;
            sort(p,p+3);
            k[i]=(c[i]<<15)|(p[0]<<10)|(p[1]<<5)|p[2];
        }
        int nn=ranks(k,n,c);if(nn==nc)break;nc=nn;
    }
    if(nc==n){
        string s((n*(n-1)/2+7)/8,0);
        for(int i=0;i<n;++i)for(U t=g.a[i]&~(bit(i+1)-1);t;t&=t-1){
            int x=c[i],y=c[lo(t)];if(x>y)swap(x,y);
            int k=y*(y-1)/2+x;s[k/8]=char((unsigned char)s[k/8]|(1u<<(k%8)));
        }
        if(best.empty()||s<best)best=s;
    }else{
        C sz{};for(int i=0;i<n;++i)++sz[c[i]];
        int j=-1;for(int i=0;i<nc;++i)if(sz[i]>1&&(j<0||sz[i]<sz[j]))j=i;
        for(int i=0;i<n;++i)if(c[i]==j){C d=c;d[i]=nc;rec(g,d,nc+1,best);}
    }
}
string canon(const G& g,const F& fp){
    C c;int nc=ranks(fp,g.n,c);string s;rec(g,c,nc,s);return s;
}
bool maximal(const G& g,const F& k,int x,int w){
    auto target=make_pair(k[x],k[w]);
    for(int y=0;y<g.n;++y)if(k[y]>=k[x]){
        for(U t=g.a[y];t;t&=t-1){
            int z=lo(t);
            if(make_pair(k[y],k[z])<=target)continue;
            U p=g.a[y]^bit(z);int i=lo(p),j=lo(p&(p-1));
            if(g.a[i]&bit(j))continue;
            if(g.noncut(y))return false;
            break;
        }
    }
    return true;
}
array<vector<G>,19> layers;
template<class Callback> void edge_orbits(const G& g,Callback use){
    unordered_set<string> seen;
    for(int i=0;i<g.n;++i)for(U t=g.a[i]&~(bit(i+1)-1);t;t&=t-1){
        int j=lo(t);G h=sub(g,i,j);
        if(seen.insert(canon(h,h.fp())).second)use(h,i,j);
    }
}
template<class Callback> void triangles(int n,Callback use){
    for(G g:layers[n-2]){
        int a=g.n-1,b=g.n++,p=g.n++,y=lo(g.a[a]);
        g.del(a,y);g.add(b,y);g.add(a,b);g.add(a,p);g.add(b,p);use(g,1);
    }
    for(G g:layers[n-4]){
        int r=g.n-1,x=g.n++,a=g.n++,b=g.n++,p=g.n++;
        g.add(r,x);g.add(x,a);g.add(x,b);g.add(a,b);g.add(a,p);g.add(b,p);use(g,2);
    }
}
void generate(){
    G g;g.n=4;for(int i=0;i<4;++i)for(int j=0;j<i;++j)g.add(i,j);
    layers[4].push_back(g);
    int known[]={0,0,0,0,1,1,2,4,5,19,19,114,85,839,509,7618,4060,83134,41301};
    for(int n=5;n<=18;++n){
        auto& dst=layers[n];
        if(n%2){
            for(const G& k:layers[n-1])
                edge_orbits(k,[&](const G& h,int,int){dst.push_back(h);});
            triangles(n,[&](const G& h,int){dst.push_back(h);});
        }else{
            unordered_set<string> keys;
            for(const G& a:layers[n-1]){
                int w=n-2;
                for(int i=0;i<w;++i)for(U t=a.a[i]&~(bit(i+1)-1)&~bit(w);t;t&=t-1){
                    G h=sub(a,i,lo(t));int x=n-1;h.add(x,w);
                    if(!h.noncut(x))continue;
                    F k=h.fp();
                    if(maximal(h,k,x,w)&&keys.insert(canon(h,k)).second)dst.push_back(h);
                }
            }
        }
        assert(dst.size()==size_t(known[n]));
    }
    cout<<"generated "<<layers[18].size()<<" simple order-18 kernels"<<endl;
}
struct Tait{
    int u[27],v[27],col[27],used[18]{},ne=0,nb[18][3];
    U black[3]{};
    void edge(int a,int b){u[ne]=a;v[ne]=b;col[ne++]=-1;}
    void assign(int i,int c){
        assert(!((used[u[i]]|used[v[i]])&bit(c)));
        col[i]=c;used[u[i]]|=bit(c);used[v[i]]|=bit(c);
    }
    bool search(U left){
        if(!left)return true;
        int j=-1,k=4;U choices=0;
        for(U t=left;t;t&=t-1){
            int i=lo(t);U q=7&~(used[u[i]]|used[v[i]]);
            if(!q)return false;
            if(pop(q)<k){j=i;k=pop(q);choices=q;if(k==1)break;}
        }
        for(U t=choices;t;t&=t-1){
            int c=lo(t);assign(j,c);
            if(search(left^bit(j)))return true;
            used[u[j]]^=bit(c);used[v[j]]^=bit(c);col[j]=-1;
        }
        return false;
    }
    bool solve(const G& g,int a=-1,int b=-1){
        for(int i=0;i<18;++i)for(U t=g.a[i]&~(bit(i+1)-1);t;t&=t-1)edge(i,lo(t));
        if(a>=0)edge(a,b);
        assert(ne==27);U left=bit(27)-1;int k=0;
        for(int i=0;i<27;++i)if(u[i]==0||v[i]==0){assign(i,k++);left^=bit(i);}
        assert(k==3);if(!search(left))return false;
        for(int i=0;i<18;++i)assert(used[i]==7);
        for(int i=0;i<27;++i){nb[u[i]][col[i]]=v[i];nb[v[i]][col[i]]=u[i];}
        for(int omit=0;omit<3;++omit){
            U seen=0,m=0;
            for(int i=0;i<18;++i)if(!(seen&bit(i))){
                U f=bit(i);seen|=f;
                while(f){
                    int j=lo(f);f&=f-1;
                    for(int c=0;c<3;++c)if(c!=omit){
                        U z=bit(nb[j][c]);
                        if(!(seen&z)){seen|=z;f|=z;if(!(m&bit(j)))m|=z;}
                        else assert(bool(m&bit(j))!=bool(m&z));
                    }
                }
            }
            assert(pop(m)==9);black[omit]=m;
        }
        return true;
    }
};
bool valid(const G& g,U b){
    for(int i=0;i<19;++i){
        bool black=b&bit(i);
        if(pop(g.a[i]&(black?b:~b))+(i==18&&black)>1)return false;
    }
    return true;
}
struct Arm{
    U pairmask[20][10]{},answer=0;
    int np[20]{};
    const G& g;
    explicit Arm(const G& arm):g(arm){
        G h=g;h.n++;h.add(18,19);
        for(int i=0;i<19;++i)for(U t=h.a[i];t;t&=t-1){
            int j=lo(t);
            for(U q=t&(t-1);q;q&=q-1){
                int k=lo(q);
                for(int x:{i,j,k}){
                    assert(np[x]<10);
                    pairmask[x][np[x]++]=(bit(i)|bit(j)|bit(k))^bit(x);
                }
            }
        }
    }
    bool dfs(U b,U w,U todo,int want){
        while(todo){
            int x=lo(todo);todo&=todo-1;
            bool bx=b&bit(x);U same=bx?b:w,force=0;
            for(int j=0;j<np[x];++j){
                U q=pairmask[x][j],s=q&same;
                if(s==q)return false;
                if(s)force|=q^s;
            }
            todo|=force&~(b|w);
            if(bx)w|=force;else b|=force;
        }
        U f=(bit(20)-1)&~(w|b);int need=want-pop(b),avail=pop(f);
        if(need<0||need>avail)return false;
        if(!f){answer=b^bit(19);return true;}
        if(!need)return dfs(b,w|f,f,want);
        if(need==avail)return dfs(b|f,w,f,want);
        U z=f&-f;
        if(2*need>=avail)return dfs(b|z,w,z,want)||dfs(b,w|z,z,want);
        return dfs(b,w|z,z,want)||dfs(b|z,w,z,want);
    }
    bool find(bool same,int weight){
        int count=(19+weight)/2;
        U b=bit(19)|(same?bit(18):0),w=same?0:bit(18);
        bool ok=dfs(b,w,b|w,count+1);
        if(ok)assert(pop(answer)==count && bool(answer&bit(18))==same && valid(g,answer));
        return ok;
    }
};
long long stats[3][5]{};
void test(const G& g,int kind,bool colorable,const Tait& t,int c){
    ++stats[kind][0];
    assert(g.n==19&&pop(g.a[18])==2);
    if(colorable){
        assert(c>=0&&c<3);
        U m=t.black[c];if(!(m&g.a[18]))m^=bit(18)-1;
        assert(pop(m)==9&&valid(g,m));++stats[kind][1];return;
    }
    Arm a(g);
    if(a.find(false,-1)){++stats[kind][2];return;}
    bool op=a.find(false,1);U mo=op?a.answer:0;
    bool sm=a.find(true,-1);U ms=sm?a.answer:0;
    ++stats[kind][op&&sm?3:4];
    cout<<"rare "<<kind<<" "<<g.text()<<" "<<op<<" "<<mo<<" "<<sm<<" "<<ms<<endl;
}
int main(){
    generate();int colored=0;
    for(const G& g:layers[18]){
        Tait t;bool ok=t.solve(g);colored+=ok;
        edge_orbits(g,[&](const G& h,int i,int j){
            int c=-1;if(ok)for(int d=0;d<3;++d)if(t.nb[i][d]==j)c=d;
            test(h,0,ok,t,c);
        });
    }
    cout<<"simple kernels colorable/noncolorable "<<colored<<" "<<41301-colored<<endl;
    triangles(19,[&](const G& g,int kind){
        int i=lo(g.a[18]),j=lo(g.a[18]&(g.a[18]-1));
        G k=g;k.del(i,18);k.del(j,18);k.n=18;
        assert((k.a[i]&bit(j))&&kind==((k.a[i]&k.a[j])?2:1));
        Tait t;bool ok=t.solve(k,i,j);
        test(g,kind,ok,t,ok?t.col[26]:-1);
    });
    cout<<"kind : total, Tait-certified L, searched L, missing L but contains R, neither"<<endl;
    for(int k=0;k<3;++k){
        assert(stats[k][0]==stats[k][1]+stats[k][2]+stats[k][3]+stats[k][4]);
        cout<<k<<" :";for(auto x:stats[k])cout<<" "<<x;cout<<endl;
    }
    return 0;
}
'''
with tempfile.TemporaryDirectory(prefix="arm19-") as d:
    p = Path(d)
    (p / "test.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "test.cpp", "-o", "test"], cwd=d, check=True)
    subprocess.run(["./test"], cwd=d, check=True)
```
