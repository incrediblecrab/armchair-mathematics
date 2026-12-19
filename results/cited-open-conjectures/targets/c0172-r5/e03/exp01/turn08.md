```python
from functools import cache
from itertools import product
from pathlib import Path
import base64, hashlib, struct, subprocess, tempfile, zlib

def edge(i,j):
    i,j = sorted((i,j))
    return 1 << (j*(j-1)//2+i)

@cache
def relabel(g,L):
    return sum(edge(L[i],L[j]) for j in range(len(L)) for i in range(j) if g&edge(i,j))

@cache
def disks(b,t):
    if b==2: return (1,) if not t else ()
    root=edge(0,b-1)
    out=[g|root for g in disks(b+1,t-1) if not g&root] if t else []
    for k in range(1,b-1):
        for u in range(t+1):
            L=tuple(range(k+1))+tuple(range(b,b+u))
            R=tuple(range(k,b))+tuple(range(b+u,b+t))
            A=[relabel(g,L) for g in disks(k+1,u)]
            B=[relabel(g,R) for g in disks(b-k,t-u)]
            out.extend(x|y|root for x in A for y in B)
    return tuple(out)

enc='''c-mD_y=oLu6y`fWcYf~Nne6P&>}F;~NnDMtOR|LlF%p%<N>~IDweSUe1M3j9NMRw`sD%<SofhH~*aj3I!CJId@J@CVJaEqa&M)UX7w|$0B?vKlAXp-0MkE)R7)WVMO)M5r>N8*Q9sdipL&!f&t<RK0d^<aDv`K=6jG=^AB5`Unre%xFaaHX=${W;G7&?z)1NUHZJI!$NZl%^-8AXQo@Q8NsnWmzX`SsCb(_O!C*o?<Q|JnukhZ{=V?#N`=Kv`+AYTFz(=qRdc6Jai#6P2STVqfWR!P?X-0$X-k-xF;%R`$mc?#VGE=elg!Qg9U|Tzo1Du<kiS2WxrX&)wb(5o(YIK9qB;qRm~@LXO)z<>jf*S@Vqtl#@(U%7`SvO4y%2_~=WFJ9{fDOh&Jut3W4xf*D>?v0+YB_s`UQ|9{Ugvod^5=wF&?WYO8fTdD{3s8??p9**It3ewZ`iFc(M=le8#j-POcwDu-0uIa>cjUPf2&U(vb7;mGJ`3rPE;5QxMJ=HgV3~#3<`Gw6be|`G}??C%F;HMqC%YOhf<}?N'''
ids=[]
i,v,shift=-1,0,0
for a in zlib.decompress(base64.b85decode(enc)):
    v|=(a&127)<<shift
    if a<128:
        i+=v
        ids.append(i)
        v=shift=0
    else: shift+=7
allrows=[(b,t,g) for b,t in product((5,6,7),range(4)) for g in disks(b,t)]
rows=[allrows[i] for i in ids]
assert len(rows)==549
assert hashlib.sha256(b''.join(struct.pack('<BBQ',*r) for r in rows)).hexdigest()=='685a9f88787aa01f53ed6aefa81b5bd3168b2494b8ef737276da8917fda0e179'

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;using I=uint32_t;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
int pos(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
struct Sector{int b,t,f,N[10]{};U g;};
vector<Sector> G;
struct Bits{
    U w[9]{};
    void add(int i){w[i/64]|=U(1)<<(i%64);}
    bool has(int i)const{return w[i/64]>>(i%64)&1;}
    void merge(const Bits &b){for(int i=0;i<9;i++)w[i]|=b.w[i];}
    bool remove(const Bits &b){U s=0;for(int i=0;i<9;i++)s|=(w[i]&=~b.w[i]);return s;}
    int size()const{int s=0;for(U x:w)s+=pc(x);return s;}
};
using Mat=array<I,25>;
struct Family{
    vector<Mat> M;vector<int> id;
    Bits hit[25][25]{};
    int L,R;
};
map<pair<int,int>,Family> memo;
// Each seam role specifies how incoming and outgoing contributions certify
// three colors in the union. Roles at the two sites are chosen independently,
// but the local table admits a pair of path roles only from one assignment.
int roles(int seen,int base,bool outgoing){
    int z=seen&~base,need=3-pc(base);
    bool full=pc(z)>=need;
    int a=outgoing?(2|int(full)):(1|2*int(full));
    if(need==2){
        int k=2;
        for(int i=0;i<4;i++)if(!(base>>i&1)){
            if(outgoing?bool(z&~(1<<i)):bool(z&(1<<i)))a|=1<<k;
            k++;
        }
    }
    return a;
}
Family& family(int ml,int el,int mr,int er,int goodHub){
    auto key=make_pair(ml+4*el+16*mr+64*er,goodHub);
    auto [it,fresh]=memo.try_emplace(key);Family &F=it->second;
    if(!fresh)return F;
    F.L=el?10:25;F.R=er?10:25;
    I lr[2][16][16]{};
    for(int j=0;j<2;j++)for(int m=0;m<16;m++)for(int e=0;e<16;e++){
        int a=roles(m,1|(1<<(j?er:el)),!j);
        int q=roles(e,1<<(j?mr:ml),!j);
        for(int u=0;u<5;u++)if(a>>u&1)lr[j][m][e]|=I(q)<<(5*u);
    }
    map<Mat,int> distinct;
    Mat zero{};distinct[zero]=0;F.M.push_back(zero);
    F.id.resize(G.size());
    for(int b=5;b<=7;b++)for(int t=0;t<=3;t++){
        int n=b+t;vector<int> off;
        for(int v=3;v<b-2;v++)off.push_back(v);
        for(int v=b;v<n;v++)off.push_back(v);
        int D=1<<(2*off.size()),W=(D+63)/64;
        vector<uint8_t> seen((1<<n)*D);
        vector<U> pass((1<<n)*W);
        int c[10]{};c[1]=ml;c[2]=el;c[b-1]=mr;c[b-2]=er;
        for(int d=0;d<D;d++){
            int z=d;for(int v:off){c[v]=z&3;z>>=2;}
            for(int v=0;v<n;v++)seen[(1<<v)*D+d]=1<<c[v];
        }
        for(int k=1;k<(1<<n);k++){
            int a=k&-k,q=k^a,r=min(3,pc(k));
            for(int d=0;d<D;d++){
                int m=seen[k*D+d]=seen[a*D+d]|seen[q*D+d];
                if(pc(m)>=r)pass[k*W+d/64]|=U(1)<<(d%64);
            }
        }
        for(int i=0;i<(int)G.size();i++){
            auto &s=G[i];if(s.b!=b||s.t!=t)continue;
            Mat M{};auto &N=s.N;
            auto Z=&seen[N[0]*D],L=&seen[N[1]*D],E=&seen[N[2]*D];
            auto R=&seen[N[b-1]*D],J=&seen[N[b-2]*D];
            for(int w=0;w<W;w++){
                U ok=D<64?(U(1)<<D)-1:~U(0);
                for(int v:off)ok&=pass[N[v]*W+w];
                while(ok){
                    int d=64*w+lo(ok);ok&=ok-1;
                    if(!(goodHub>>Z[d]&1))continue;
                    I l=lr[0][L[d]][E[d]],r=lr[1][R[d]][J[d]];
                    while(l){int u=lo(l);l&=l-1;M[u]|=r;}
                }
            }
            auto [p,newClass]=distinct.emplace(M,F.M.size());
            if(newClass)F.M.push_back(M);
            F.id[i]=p->second;
            for(int u=0;u<F.L;u++)for(I z=M[u];z;z&=z-1)F.hit[lo(z)][u].add(i);
        }
    }
    return F;
}
struct Work{int i,j;Bits k;};
vector<Work> work;
void apply(const Family &A,const Family &B,const Family &C){
    assert(A.R==B.L&&B.R==C.L&&C.R==A.L);
    int nb=B.M.size();
    vector<int> cache(A.M.size()*nb,-1);
    vector<Bits> masks;
    int out=0;
    for(int ix=0;ix<(int)work.size();ix++){
        auto &w=work[ix];int a=A.id[w.i],b=B.id[w.j];
        bool left=true;
        if(a&&b){
            int &v=cache[a*nb+b];
            if(v<0){
                Bits cover{};
                for(int r=0;r<A.L;r++){
                    I y=0;
                    for(I z=A.M[a][r];z;z&=z-1)y|=B.M[b][lo(z)];
                    for(;y;y&=y-1)cover.merge(C.hit[r][lo(y)]);
                }
                v=masks.size();masks.push_back(cover);
            }
            left=w.k.remove(masks[v]);
        }
        if(left){if(out!=ix)work[out]=w;out++;}
    }
    work.resize(out);
}
pair<long long,long long> stats(){
    long long tot=0,same=0;
    for(auto &w:work){tot+=w.k.size();same+=w.i==w.j&&w.k.has(w.i);}
    return {tot,3*tot-2*same};
}
struct Pattern{array<int,3> m,e;int base,priority;};
int main(){
    int b,t;U g;
    while(cin>>b>>t>>g){
        Sector s{};s.b=b;s.t=t;s.g=g;
        s.f=2*((g>>pos(0,2))&1)+((g>>pos(0,b-2))&1);
        for(int j=1;j<b+t;j++)for(int i=0;i<j;i++)if(g>>pos(i,j)&1){
            s.N[i]|=1<<j;s.N[j]|=1<<i;
        }
        G.push_back(s);
    }
    int n=G.size();assert(n==549);
    auto simple=[&](int a,int b){return !(G[a].f&1)||!(G[b].f&2);};
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(simple(i,j)){
        Work w{i,j,{}};
        for(int k=i+(j!=i);k<n;k++)if(simple(j,k)&&simple(k,i))w.k.add(k);
        if(w.k.size())work.push_back(w);
    }
    auto [neck,tot]=stats();assert(tot==154409560);
    cout<<"initial rotation classes "<<neck<<" ordered "<<tot<<endl;
    vector<Pattern> P;
    for(int w=0;w<4096;w++){
        int a[6],z=w,hi=0;bool ok=true;
        for(int &v:a){v=z%4;z/=4;ok&=v<=hi+1;hi=max(hi,v);}
        if(!ok)continue;
        Pattern p{};int ee=0;
        for(int i=0;i<3;i++){
            int m=p.m[i]=a[i],e=p.e[i]=a[i+3];
            p.base|=1<<m;ee|=1<<e;
            p.priority+=(e!=0)*3+(m!=e)+(a[(i+1)%3]!=e);
        }
        p.priority+=3*pc(ee);P.push_back(p);
    }
    stable_sort(P.begin(),P.end(),[](auto &a,auto &b){
        return make_pair(pc(a.base),a.priority)>make_pair(pc(b.base),b.priority);
    });
    int pats=0,joins=0,byM[4]{};
    auto start=chrono::steady_clock::now();
    for(auto p:P){
        if(work.empty())break;
        int d=pc(p.base),good=0,full=65535;
        for(int mask=0;mask<16;mask++)if(pc(mask|p.base)>=3)good|=1<<mask;
        vector<array<int,3>> choices;
        if(d==3)choices.push_back({full,full,full});
        else{
            for(int i=0;i<3;i++){
                array<int,3> a{full,full,full};a[i]=good;choices.push_back(a);
            }
            if(d==1)for(int j=0;j<3;j++)for(int a=0;a<4;a++)if(!(p.base>>a&1))
                for(int b=0;b<4;b++)if(a!=b&&!(p.base>>b&1)){
                    array<int,3> v{full,full,full};
                    for(int i=0;i<2;i++){
                        int mask=0;
                        for(int s=0;s<16;s++)if(s&(1<<(i?b:a)))mask|=1<<s;
                        v[(j+i)%3]=mask;
                    }
                    choices.push_back(v);
                }
        }
        for(auto v:choices){
            Family *F[3];
            for(int i=0;i<3;i++){
                int j=(i+1)%3;F[i]=&family(p.m[i],p.e[i],p.m[j],p.e[j],v[i]);
            }
            apply(*F[0],*F[1],*F[2]);joins++;
            if(work.empty())break;
        }
        pats++;byM[d]++;
        bool endClass=pats==(int)P.size()||pc(P[pats].base)!=d;
        if(pats==1||pats==8||pats%64==0||endClass||work.empty()){
            auto [x,y]=stats();
            cout<<"patterns "<<pats<<" middle colors "<<d<<" remaining rotation/ordered "
                <<x<<"/"<<y<<" active pairs "<<work.size()<<" seconds "
                <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        }
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
    }
    cout<<"canonical seam colorings tried by 1/2/3 middle colors: "<<byM[1]<<" "
        <<byM[2]<<" "<<byM[3]<<"; hub allocations tried "<<joins
        <<"; patterns available "<<P.size()<<endl;
    int examples=0;
    for(auto &w:work)for(int k=0;k<n&&examples<8;k++)if(w.k.has(k)){
        cout<<"unresolved";
        for(int i:{w.i,w.j,k})cout<<" ("<<G[i].b<<","<<G[i].t<<","<<G[i].g<<")";
        cout<<endl;examples++;
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'join.cpp'
    p.write_text(src)
    exe=Path(d)/'join'
    subprocess.run(['g++','-O3','-march=native','-std=c++17',str(p),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],input=''.join(f'{b} {t} {g}\n' for b,t,g in rows),text=True,check=True)
```
