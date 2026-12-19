```python
from functools import cache
from itertools import product
from pathlib import Path
import tempfile, subprocess

def edge(i,j):
    i,j=sorted((i,j))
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

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using I=uint32_t;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
int ep(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
int wk(int a){return a==4?31:(1|(1<<a));}
struct Site{
    int len,code[16];
    Site(int base){
        len=pc(base)==2?2:5;
        for(int s=0;s<16;s++){
            int z=s&~base;
            if(len==2)code[s]=bool(z);
            else code[s]=!z?0:pc(z)>=2?4:1+pc((z-1)&~base);
        }
    }
};
struct Pattern{
    array<int,5> cols;
    Site hub,l,r,x,y;
    int o;
    Pattern(array<int,5> c,int pos):cols(c),hub((1<<c[1])|(1<<c[3])),
       l((1<<c[0])|(1<<c[2])),r((1<<c[0])|(1<<c[4])),
       x(1<<c[1]),y(1<<c[3]),o(pos){}
};
struct Sector{int b,t,f,sz=0;U g;int N[10]{};vector<I> T;};
int main(){
    vector<Pattern> P;int width=0;
    for(int w=0;w<256;w++){
        int z=w,m=0;array<int,5> a{};
        bool ok=true;
        for(int i=1;i<5;i++){
            int v=a[i]=z%4;z/=4;
            if(v>m+1)ok=false;
            m=max(m,v);
        }
        if(ok){P.emplace_back(a,width);auto &p=P.back();width+=p.hub.len*p.l.len*5;}
    }
    cout<<"canonical path patterns "<<P.size()<<" 32-bit rows/sector "<<width<<endl;
    vector<Sector> G;
    int b,t;U g;
    while(cin>>b>>t>>g){
        Sector s{};s.b=b;s.t=t;s.g=g;
        s.f=2*((g>>ep(0,2))&1)+((g>>ep(0,b-2))&1);
        for(int j=1;j<b+t;j++)for(int i=0;i<j;i++)if(g>>ep(i,j)&1){
            s.N[i]|=1<<j;s.N[j]|=1<<i;
        }
        s.T.resize(width);G.push_back(move(s));
    }
    for(b=5;b<=7;b++)for(t=0;t<=3;t++){
        int n=b+t;
        vector<int> off;
        for(int i=3;i<b-2;i++)off.push_back(i);
        for(int i=b;i<n;i++)off.push_back(i);
        int D=1<<(2*off.size()),W=(D+63)/64;
        vector<unsigned char> seen((1<<n)*D);
        vector<U> pass((1<<n)*W);
        for(auto &p:P){
            int c[10]={};
            c[0]=p.cols[0];c[1]=p.cols[1];c[2]=p.cols[2];
            c[b-1]=p.cols[3];c[b-2]=p.cols[4];
            for(int d=0;d<D;d++){
                int x=d;for(int v:off){c[v]=x&3;x>>=2;}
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
            I rb[256]{};
            for(int a=0;a<16;a++)for(int q=0;q<16;q++){
                int m=p.r.code[a],e=p.y.code[q];
                for(int u=0;u<p.r.len;u++)if(wk(m)>>u&1)
                    rb[16*a+q]|=I(wk(e))<<(5*u);
            }
            for(auto &s:G)if(s.b==b&&s.t==t){
                const auto &N=s.N;
                auto A=&seen[N[0]*D],B=&seen[N[1]*D],C=&seen[N[2]*D];
                auto F=&seen[N[b-1]*D],J=&seen[N[b-2]*D];
                I *T=s.T.data()+p.o;
                int stride=p.l.len*5;
                for(int w=0;w<W;w++){
                    U ok=(D<64)?((U(1)<<(D%64))-1):~U(0);
                    for(int v:off)ok&=pass[N[v]*W+w];
                    while(ok){
                        int d=w*64+lo(ok);ok&=ok-1;
                        int k=p.hub.code[A[d]]*stride+5*p.l.code[B[d]]+p.x.code[C[d]];
                        T[k]|=rb[16*F[d]+J[d]];
                    }
                }
                // Independent downward closure in each coordinate of a
                // single assignment's guarantees, never join two assignments.
                for(int h=0;h<p.hub.len;h++){
                    I *Q=T+h*stride;
                    for(int i=0;i<p.l.len;i++){
                        I *R=Q+5*i;
                        for(int e=1;e<=3;e++)R[e]|=R[4];
                        R[0]|=R[1]|R[2]|R[3];
                    }
                    for(int j=0;j<5;j++){
                        if(p.l.len==5){
                            for(int i=1;i<=3;i++)Q[5*i+j]|=Q[20+j];
                            Q[j]|=Q[10+j]|Q[15+j];
                        }
                        Q[j]|=Q[5+j];
                    }
                }
                for(int j=0;j<stride;j++){
                    if(p.hub.len==5){
                        for(int i=1;i<=3;i++)T[i*stride+j]|=T[4*stride+j];
                        T[j]|=T[2*stride+j]|T[3*stride+j];
                    }
                    T[j]|=T[stride+j];
                }
            }
        }
        cerr<<"completed "<<b<<","<<t<<"\n";
    }
    vector<int> ord(G.size());iota(ord.begin(),ord.end(),0);
    for(auto &s:G)for(I x:s.T)s.sz+=pc(x);
    stable_sort(ord.begin(),ord.end(),[&](int a,int b){return G[a].sz<G[b].sz;});
    auto sub=[&](int a,int b){
        const I *x=G[a].T.data(),*y=G[b].T.data();
        for(int i=0;i<width;i+=8){
            I z=0;
            for(int j=i;j<min(i+8,width);j++)z|=x[j]&~y[j];
            if(z)return false;
        }
        return true;
    };
    vector<int> mins[4],dup(4);
    vector<int> cover(G.size());
    for(int i:ord){
        bool skip=false;
        for(int a:mins[G[i].f])if(sub(a,i)){
            cover[a]++;dup[G[i].f]+=(G[a].sz==G[i].sz);skip=true;break;
        }
        if(!skip){mins[G[i].f].push_back(i);cover[i]=1;}
    }
    long long total=0;
    for(int f=0;f<4;f++){
        auto &M=mins[f];cout<<"flags "<<f<<" full-table minima "<<M.size()
            <<" rows(bits) range "<<G[M.front()].sz<<".."<<G[M.back()].sz
            <<" largest bucket "<<cover[*max_element(M.begin(),M.end(),[&](int a,int b){
                return cover[a]<cover[b];})]<<endl;
        for(int g=0;g<4;g++)for(int h=0;h<4;h++)
            if(!((f&1)&&(g&2))&&!((g&1)&&(h&2))&&!((h&1)&&(f&2)))
                total+=(long long)M.size()*mins[g].size()*mins[h].size();
    }
    cout<<"simple ordered unrestricted minimal triples "<<total<<endl;
    for(int f=0;f<4;f++){
        cout<<"first 5 minima of flag "<<f;
        for(int j=0;j<min(5,int(mins[f].size()));j++){
            auto &s=G[mins[f][j]];cout<<" ("<<s.b<<","<<s.t<<","<<s.g<<","<<s.sz<<")";
        }
        cout<<endl;
    }
}
'''
data=''.join(f'{b} {t} {g}\n' for b,t in product((5,6,7),range(4)) for g in disks(b,t))
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'sector.cpp'
    p.write_text(src)
    exe=Path(d)/'sector'
    subprocess.run(['g++','-O3','-march=native','-std=c++17',str(p),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],input=data,text=True,check=True)
```
