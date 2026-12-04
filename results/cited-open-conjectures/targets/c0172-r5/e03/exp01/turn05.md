```python
from functools import cache
from itertools import product
import subprocess, tempfile
from pathlib import Path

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
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
constexpr int prevc[]={0,3,1,2};
struct Tab{U row[4][55]{};};
struct Sector{int b,t,f,sz=0; U g; array<int,10> N{}; Tab T;};
vector<Sector> G;
int bitpos(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
int offset(int h,int e){return 10*e+15*(h<e);}
// State on a glued site: incoming side supplies nothing/all, or supplies
// a named extra color while outgoing side supplies a different extra color.
int roles(int seen,int base,bool outgoing,const int *frame){
    int z=seen&~base,need=3-pc(base);
    bool all=pc(z)>=need;
    int a=outgoing?(2|int(all)):(1|2*int(all));
    if(need==2){
        int k=2;
        for(int i=0;i<4;i++)if(!(base&(1<<frame[i]))){
            int col=1<<frame[i];
            if(outgoing?bool(z&~col):bool(z&col)) a|=1<<k;
            k++;
        }
    }
    return a;
}
int main(){
    int b,t;U g;
    while(cin>>b>>t>>g){
        Sector s{};s.b=b;s.t=t;s.g=g;
        s.f=2*((g>>bitpos(0,2))&1)+((g>>bitpos(0,b-2))&1);
        for(int j=1;j<b+t;j++)for(int i=0;i<j;i++)if(g>>bitpos(i,j)&1){
            s.N[i]|=1<<j;s.N[j]|=1<<i;
        }
        G.push_back(s);
    }
    for(b=5;b<=7;b++)for(t=0;t<=3;t++){
        int n=b+t;
        vector<int> off;
        for(int i=3;i<b-2;i++)off.push_back(i);
        for(int i=b;i<n;i++)off.push_back(i);
        int D=1<<(2*off.size()),W=(D+63)/64;
        vector<unsigned char> seen((1<<n)*D);
        vector<U> pass((1<<n)*W);
        int fr[2][4]={{0,1,2,3},{0,2,3,1}};
        for(int h=0;h<4;h++)for(int e=0;e<4;e++)for(int f=0;f<4;f++){
            int ends[]={fr[0][e],fr[1][f]};
            int base[10]={};base[0]=h;base[1]=1;base[b-1]=2;
            base[2]=ends[0];base[b-2]=ends[1];
            for(int d=0;d<D;d++){
                int x=d;for(int v:off){base[v]=x&3;x>>=2;}
                for(int v=0;v<n;v++)seen[(1<<v)*D+d]=1<<base[v];
            }
            fill(pass.begin(),pass.end(),0);
            for(int k=1;k<(1<<n);k++){
                int a=k&-k,p=k^a,r=min(3,pc(k));
                for(int d=0;d<D;d++){
                    int m=seen[k*D+d]=seen[a*D+d]|seen[p*D+d];
                    if(pc(m)>=r)pass[k*W+d/64]|=U(1)<<(d%64);
                }
            }
            U lr[2][256]{};
            for(int j=0;j<2;j++)for(int m=0;m<16;m++)for(int z=0;z<16;z++){
                int a=roles(m,(1<<h)|(1<<ends[j]),j==0,fr[j]);
                int q=roles(z,1<<fr[j][1],j==0,fr[j]);
                for(int u=0;u<5;u++)if(a>>u&1)
                    lr[j][16*m+z]|=U(q)<<(5*u);
            }
            int ofs=offset(h,e),ofr=offset(prevc[h],f);
            for(Sector &s:G)if(s.b==b&&s.t==t){
                const auto &N=s.N;
                U rows[25]{};
                auto L1=&seen[N[1]*D],L2=&seen[N[2]*D];
                auto R1=&seen[N[b-1]*D],R2=&seen[N[b-2]*D];
                for(int w=0;w<W;w++){
                    U ok=(D<64)?((U(1)<<(D%64))-1):~U(0);
                    for(int v:off)ok&=pass[N[v]*W+w];
                    while(ok){
                        int d=w*64+lo(ok);ok&=ok-1;
                        U l=lr[0][16*L1[d]+L2[d]],r=lr[1][16*R1[d]+R2[d]];
                        while(l){int i=lo(l);l&=l-1;rows[i]|=r;}
                    }
                }
                for(int i=0;i<(h==e?25:10);i++)
                    s.T.row[h][ofs+i]|=rows[i]<<ofr;
            }
        }
        cerr<<"completed arc/interiors "<<b-4<<"/"<<t<<"\n";
    }
    vector<int> ord(G.size());iota(ord.begin(),ord.end(),0);
    for(auto &s:G)for(auto &h:s.T.row)for(U x:h)s.sz+=pc(x);
    stable_sort(ord.begin(),ord.end(),[](int a,int b){return G[a].sz<G[b].sz;});
    vector<int> mins;
    auto sub=[](int a,int b){
        for(int h=0;h<4;h++)for(int r=0;r<55;r++)
            if(G[a].T.row[h][r]&~G[b].T.row[h][r])return false;
        return true;
    };
    for(int i:ord){
        bool skip=false;
        for(int a:mins)if(G[a].f==G[i].f&&sub(a,i)){skip=true;break;}
        if(!skip)mins.push_back(i);
    }
    vector<int> cnt(4);
    for(auto a:mins)cnt[G[a].f]++;
    cout<<"distinct-middle joint minima by chords 00,01,10,11:";
    for(int c:cnt)cout<<" "<<c;cout<<endl;
    int n=mins.size();
    vector<Tab> tr(n);
    for(int i=0;i<n;i++)for(int h=0;h<4;h++)for(int r=0;r<55;r++){
        U z=G[mins[i]].T.row[h][r];
        while(z){int k=lo(z);z&=z-1;tr[i].row[h][k]|=U(1)<<r;}
    }
    auto simple=[](int i,int j){return !(G[i].f&1)||!(G[j].f&2);};
    long long total=0,bad=0;
    int hardlim=min(n,500);
    for(int i=0;i<hardlim;i++)for(int j=0;j<hardlim;j++){
        int a=mins[i],b=mins[j];if(!simple(a,b))continue;
        Tab close;
        for(int h=0;h<4;h++){
            int q=prevc[h],v=prevc[q];
            for(int r=0;r<55;r++){
                U x=G[a].T.row[h][r],y=0;
                while(x){int k=lo(x);x&=x-1;y|=G[b].T.row[q][k];}
                close.row[v][r]=y;
            }
        }
        for(int k=0;k<hardlim;k++){
            int c=mins[k];if(!simple(b,c)||!simple(c,a))continue;
            total++;
            bool ok=false;
            for(int h=0;h<4&&!ok;h++)for(int r=0;r<55;r++)
                if(close.row[h][r]&tr[k].row[h][r]){ok=true;break;}
            if(!ok){
                if(bad<8){cout<<"unresolved";
                    for(int z:{a,b,c})cout<<" ("<<G[z].b<<","<<G[z].t<<","<<G[z].g<<")";
                    cout<<"\n";
                }
                bad++;
            }
        }
    }
    cout<<"tested "<<hardlim<<"/"<<n<<" minima; simple ordered triples "<<total
        <<"; no witness with three distinct middle colors "<<bad<<endl;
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
