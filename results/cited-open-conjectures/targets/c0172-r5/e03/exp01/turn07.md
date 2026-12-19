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
    return sum(edge(L[i],L[j]) for j in range(len(L)) for i in range(j) if g & edge(i,j))

@cache
def disks(b,t):
    if b == 2:
        return (1,) if not t else ()
    root = edge(0,b-1)
    out = [g|root for g in disks(b+1,t-1) if not g&root] if t else []
    for k in range(1,b-1):
        for u in range(t+1):
            L = tuple(range(k+1))+tuple(range(b,b+u))
            R = tuple(range(k,b))+tuple(range(b+u,b+t))
            A = [relabel(g,L) for g in disks(k+1,u)]
            B = [relabel(g,R) for g in disks(b-k,t-u)]
            out.extend(x|y|root for x in A for y in B)
    return tuple(out)

src = r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t; using I=uint32_t;
int pc(U x){return __builtin_popcountll(x);}
int pos(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
int weak(int x){return x==4?31:(1|(1<<x));}
struct Site{
    int n,c[16];
    Site(int base):n(pc(base)==2?2:5){
        for(int s=0;s<16;s++){
            int z=s&~base;
            c[s]= n==2 ? !!z : !z ? 0 : pc(z)>=2 ? 4 : 1+pc((z-1)&~base);
        }
    }
};
struct Pattern{
    array<int,5> a;
    Site hub,l,x,r,y;
    int o;
    Pattern(array<int,5> a,int o):a(a),hub((1<<a[1])|(1<<a[3])),
      l(1|(1<<a[2])),x(1<<a[1]),r(1|(1<<a[4])),y(1<<a[3]),o(o){}
};
struct Gph{int b,t,f,N[10]{},size=0;U g;vector<I> T;};
int main(){
    vector<Pattern> P;int width=0;
    for(int w=0;w<256;w++){
        int z=w,m=0;array<int,5> a{};bool ok=true;
        for(int i=1;i<5;i++){int v=a[i]=z%4;z/=4;ok&=v<=m+1;m=max(m,v);}
        if(ok){P.emplace_back(a,width);auto &p=P.back();width+=p.hub.n*p.l.n*5;}
    }
    vector<Gph> G;int b,t;U g;
    while(cin>>b>>t>>g){
        Gph s{};s.b=b;s.t=t;s.g=g;
        s.f=2*((g>>pos(0,2))&1)+((g>>pos(0,b-2))&1);
        for(int j=1;j<b+t;j++)for(int i=0;i<j;i++)if(g>>pos(i,j)&1){
            s.N[i]|=1<<j;s.N[j]|=1<<i;
        }
        s.T.resize(width);G.push_back(move(s));
    }
    for(b=5;b<=7;b++)for(t=0;t<=3;t++){
        int n=b+t;vector<int> off;
        for(int i=3;i<b-2;i++)off.push_back(i);
        for(int i=b;i<n;i++)off.push_back(i);
        int D=1<<(2*off.size()),W=(D+63)/64;
        vector<uint8_t> seen((1<<n)*D);
        vector<U> pass((1<<n)*W);
        for(auto &p:P){
            int c[10]={};
            c[1]=p.a[1];c[2]=p.a[2];c[b-1]=p.a[3];c[b-2]=p.a[4];
            for(int d=0;d<D;d++){
                int z=d;for(int v:off){c[v]=z&3;z>>=2;}
                for(int v=0;v<n;v++)seen[(1<<v)*D+d]=1<<c[v];
            }
            fill(pass.begin(),pass.end(),0);
            for(int k=1;k<(1<<n);k++){
                int a=k&-k,q=k^a,r=min(3,pc(k));
                for(int d=0;d<D;d++){
                    int m=seen[k*D+d]=seen[a*D+d]|seen[q*D+d];
                    if(pc(m)>=r)pass[k*W+d/64]|=U(1)<<(d%64);
                }
            }
            I rb[16][16]{};
            for(int m=0;m<16;m++)for(int z=0;z<16;z++){
                for(int i=0;i<p.r.n;i++)if(weak(p.r.c[m])>>i&1)
                    rb[m][z]|=I(weak(p.y.c[z]))<<(5*i);
            }
            for(auto &s:G)if(s.b==b&&s.t==t){
                auto &N=s.N;I *T=s.T.data()+p.o;int stride=p.l.n*5;
                const auto A=&seen[N[0]*D],B=&seen[N[1]*D],C=&seen[N[2]*D];
                const auto F=&seen[N[b-1]*D],J=&seen[N[b-2]*D];
                for(int w=0;w<W;w++){
                    U ok=D<64?(U(1)<<D)-1:~U(0);
                    for(int v:off)ok&=pass[N[v]*W+w];
                    while(ok){
                        int d=64*w+__builtin_ctzll(ok);ok&=ok-1;
                        T[p.hub.c[A[d]]*stride+5*p.l.c[B[d]]+p.x.c[C[d]]]|=rb[F[d]][J[d]];
                    }
                }
                // Downward closure of each coordinate, not pooling the
                // observed masks of two assignments into a stronger row.
                auto close=[](I *start,int len,int step){
                    if(len==5){
                        for(int i=1;i<=3;i++)start[i*step]|=start[4*step];
                        start[0]|=start[2*step]|start[3*step];
                    }
                    start[0]|=start[step];
                };
                for(int h=0;h<p.hub.n;h++){
                    I *Q=T+h*stride;
                    for(int i=0;i<p.l.n;i++)close(Q+5*i,5,1);
                    for(int j=0;j<5;j++)close(Q+j,p.l.n,5);
                }
                for(int j=0;j<stride;j++)close(T+j,p.hub.n,stride);
            }
        }
    }
    vector<int> ord(G.size());iota(ord.begin(),ord.end(),0);
    for(auto &s:G)for(I x:s.T)s.size+=pc(x);
    stable_sort(ord.begin(),ord.end(),[&](int a,int b){return G[a].size<G[b].size;});
    vector<int> M[4],owner(G.size(),-1);
    auto sub=[&](int a,int b){
        for(int j=0;j<width;j++)if(G[a].T[j]&~G[b].T[j])return false;
        return true;
    };
    for(int i:ord){
        for(int a:M[G[i].f])if(sub(a,i)){owner[i]=a;break;}
        if(owner[i]<0){owner[i]=i;M[G[i].f].push_back(i);}
    }
    int distinct[4]{};
    sort(ord.begin(),ord.end(),[&](int i,int j){
        auto &a=G[i],&b=G[j];return tie(a.f,a.size,a.T)<tie(b.f,b.size,b.T);
    });
    for(int j=0;j<(int)ord.size();j++){
        auto &s=G[ord[j]];
        if(!j||s.f!=G[ord[j-1]].f||s.T!=G[ord[j-1]].T)distinct[s.f]++;
    }
    for(int f=0;f<4;f++){
        cerr<<"flags "<<f<<" distinct full tables "<<distinct[f]<<" minima "<<M[f].size()<<"\n";
        for(int i:M[f])cout<<i<<"\n";
    }
    for(int i=0;i<(int)G.size();i++)assert(owner[i]>=0&&sub(owner[i],i)&&G[i].f==G[owner[i]].f);
}
'''
rows = [(b,t,g) for b,t in product((5,6,7),range(4)) for g in disks(b,t)]
data = ''.join(f'{b} {t} {g}\n' for b,t,g in rows).encode()
with tempfile.TemporaryDirectory() as d:
    p = Path(d)/'tables.cpp'
    p.write_text(src)
    exe = Path(d)/'tables'
    subprocess.run(['g++','-O3','-std=c++17',str(p),'-o',str(exe)],check=True)
    ids = sorted(map(int,subprocess.check_output([str(exe)],input=data).split()))
assert len(ids)==len(set(ids))==549
selected = b''.join(struct.pack('<BBQ',*rows[i]) for i in ids)
print("representatives SHA256 (disk order, <BBQ):",hashlib.sha256(selected).hexdigest())
# Runs are isolated. Export delta-coded indices so the next run can spend
# its full time budget on the unrestricted three-way join.
delta = [b-a for a,b in zip([-1]+ids,ids)]
buf = bytearray()
for n in delta:
    while n>=128:
        buf.append(128+(n&127))
        n >>= 7
    buf.append(n)
print("549 representative indices (positive LEB128 deltas, initial index -1, zlib/base85):")
print(base64.b85encode(zlib.compress(buf,9)).decode())
```
