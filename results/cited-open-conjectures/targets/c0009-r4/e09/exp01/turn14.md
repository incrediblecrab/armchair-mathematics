```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Width 18 at maximum degree 25. For each marked interleaving, propagate
# on the actual 40 positions, not just the 18-position core. Do not assign
# an optional core edge merely because it increases the anchor rank.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
#include <random>
using namespace std;
using U=unsigned long long;
U bit(int i){return 1ULL<<i;}
U low(int n){return bit(n)-1;}
int pc(U x){return __builtin_popcountll(x);}
int lb(U x){return __builtin_ctzll(x);}
using G=array<U,40>;
void edge(G&g,int i,int j){g[i]|=bit(j);g[j]|=bit(i);}

// Compute for ALL edges whether coloring just that edge red would finish
// either path. For i->j the earlier part ends at i, approaching from beyond
// j, and the later part starts at j using only positions strictly after i.
bool pathunits(const G&r,G&b,int n){
    int L[40][40],R[40][40],A[40][40],B[40][40];
    for(int i=n-1;i>=0;--i){
        L[i][i]=R[i][i]=1;
        for(int j=i+1;j<n;++j){
            bool e=r[i]&bit(j);
            L[i][j]=max(L[i][j-1],1+e*R[i+1][j]);
            R[i][j]=max(R[i+1][j],1+e*L[i][j-1]);
            if(L[i][j]>=10 || R[i][j]>=10)return false;
        }
    }
    for(int i=0;i<n;++i)for(int j=n-1;j>i;--j){
        int a=0,c=0;
        if(j+1<n){
            a=A[i][j+1];
            if(r[i]&bit(j+1))a=max(a,B[i][j+1]+1);
        }
        if(i){
            c=B[i-1][j];
            if(r[j]&bit(i-1))c=max(c,A[i-1][j]+1);
        }
        A[i][j]=a;B[i][j]=c;
        if(max(a+1+R[i+1][j],c+1+L[i][j-1])>=10)edge(b,i,j);
    }
    return true;
}
bool direct(const G&r,int n){
    int p[]={0,9,1,8,2,7,3,6,4,5};
    for(U t=0;t<bit(n);++t)if(pc(t)==10){
        int v[10],k=0;for(U z=t;z;z&=z-1)v[k++]=lb(z);
        for(int f=0;f<2;++f){
            bool ok=true;
            for(int j=1;j<10;++j)
                ok&=bool(r[v[f?9-p[j-1]:p[j-1]]]&bit(v[f?9-p[j]:p[j]]));
            if(ok)return true;
        }
    }
    return false;
}
// Forbid every edge completing a forward blue P4 in the given list.
bool nofour(G&r,const G&b,const int *v,int n){
    int left[40],right[40];
    for(int i=0;i<n;++i){
        left[i]=1;
        for(int j=0;j<i;++j)if(b[v[i]]&bit(v[j]))left[i]=max(left[i],1+left[j]);
        if(left[i]>=4)return false;
    }
    for(int j=n-1;j>=0;--j){
        right[j]=1;
        for(int t=j+1;t<n;++t)if(b[v[j]]&bit(v[t]))right[j]=max(right[j],1+right[t]);
        for(int i=0;i<j;++i)if(left[i]+right[j]>=4)edge(r,v[i],v[j]);
    }
    return true;
}
struct Core{U q;int mark;G r,b;};
bool close(G&r,G&b,int n,U q,int mark,int u){
    const U all=low(n),win=low(18)<<u,s=win^q;
    int order[40];for(int i=0;i<n;++i)order[i]=i;
    for(;;){
        G oldr=r,oldb=b;
        if(!pathunits(r,b,n))return false;
        if(!nofour(r,b,order+u,18))return false;
        if(n==40){
            // Every blue neighborhood read cyclically avoids forward P4.
            // Thus this propagates blue-cycle clauses without rotating red.
            for(int i=0;i<n;++i){
                int v[40],m=0;
                for(U z=b[i]&~low(i+1);z;z&=z-1)v[m++]=lb(z);
                for(U z=b[i]&low(i);z;z&=z-1)v[m++]=lb(z);
                if(!nofour(r,b,v,m))return false;
            }
        }
        int spent=0,d[40]{},cross[40]{};
        for(int i=0;i<n;++i){
            if(r[i]&b[i])return false;
            if(pc(b[i])>25)return false;
            if(bit(i)&win){
                U opp=(q&bit(i))?s:q;
                cross[i]=pc(r[i]&opp);
                int extra=0;
                // If q sees an S between the marked anchor and q, it
                // sees only sinks among the 16 exterior blue neighbors
                // of that anchor. All sinks form a red clique of size <=9.
                if((q&bit(i)) && i>mark && (b[i]&s&low(i)&~low(mark+1)))extra=7;
                d[i]=max(0,cross[i]+extra-6);
            }
            d[i]=max(d[i],pc(r[i])-14);
            spent+=d[i];
        }
        if(spent>8 || d[mark])return false;
        if(n==40){
            for(int i=0;i<n;++i){
                int maxred=i==mark?14:14+d[i]+8-spent;
                if(pc(r[i])==maxred){
                    for(U z=all&~(r[i]|b[i]|bit(i));z;z&=z-1)edge(b,i,lb(z));
                }
                if(pc(b[i])==25){
                    for(U z=all&~(r[i]|b[i]|bit(i));z;z&=z-1)edge(r,i,lb(z));
                }
            }
        }
        for(int i=u;i<u+18;++i){
            U own=(q&bit(i))?q:s,opp=win^own;
            for(U t=own&~low(i+1);t;t&=t-1){
                int j=lb(t);U arc=low(j)&~low(i+1);
                int shared=pc(r[i]&r[j]&opp);
                int possible=pc(arc&opp&~(r[i]|r[j]));
                // If there is a common blue vertex inside (i,j), the common
                // exterior neighbors form a red clique, and both open arcs
                // contain at most nine common neighbors each.
                int need=max({1+shared,10+shared-possible,1+cross[i]+cross[j]});
                int avail=8-spent+d[i]+d[j];
                if(need>avail){
                    for(U z=b[i]&arc;z;z&=z-1)edge(r,j,lb(z));
                    for(U z=b[j]&arc;z;z&=z-1)edge(r,i,lb(z));
                }else if(b[i]&b[j]&arc){
                    for(U z=b[i]&b[j]&~arc&opp;z;z&=z-1){
                        int v=lb(z);
                        if(4+cross[i]+cross[j]+cross[v]>avail+d[v])return false;
                    }
                }
            }
        }
        if(oldr==r && oldb==b)return true;
    }
}
int main(){
    mt19937 gen(614);
    for(int test=0;test<70;++test){
        int n=10+test%4;G r{},b{};
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)if(gen()%5<3)edge(r,i,j);
        bool ok=pathunits(r,b,n);assert(ok==!direct(r,n));
        if(ok)for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)if(!(r[i]&bit(j))){
            G g=r;edge(g,i,j);assert(bool(b[i]&bit(j))==direct(g,n));
        }
    }
    vector<Core> cores;
    for(U q=0;q<bit(18);++q)if(pc(q)==9){
        U s=low(18)^q;G r{},b{};
        for(int i=0;i<18;++i)r[i]=((q&bit(i))?q:s)^bit(i);
        assert(pathunits(r,b,18));
        for(int a=0;a<lb(s);++a){
            G rb=r,bb=b;
            for(U t=s;t;t&=t-1)edge(bb,a,lb(t));
            if(close(rb,bb,18,q,a,0))cores.push_back({q,a,rb,bb});
        }
    }
    printf("Normalized marked interleavings passing core-only closure: %zu\n",cores.size());
    fflush(stdout);
    int starts[]={0,22,1,21,2,20,3,19,4,18,5,17,6,16,7,15,8,14,9,13,10,12,11};
    auto begin=chrono::steady_clock::now();
    for(int u:starts){
        int count=0;array<int,9> marks{};vector<pair<U,int>> first;
        for(auto &c:cores){
            U q=c.q<<u,s=(low(18)^c.q)<<u;int a=c.mark+u;
            G r{},b{};
            for(int i=0;i<18;++i){r[u+i]=c.r[i]<<u;b[u+i]=c.b[i]<<u;}
            // On Q+x, the orientation starting at the exterior vertex x
            // has a unique incident path edge, to the far end of Q.
            for(int x=0;x<40;++x)if(x<u || x>=u+18){
                for(U g:{q,s})edge(b,x,x<u?63-__builtin_clzll(g):lb(g));
            }
            if(close(r,b,40,q,a,u)){
                ++count;++marks[c.mark];
                if(first.size()<5)first.emplace_back(c.q,c.mark);
            }
        }
        printf("start %d: %d marked survivors, by offset",u,count);
        for(int k:marks)printf(" %d",k);
        printf("; first (relative Q mask,mark)");
        for(auto [q,a]:first)printf(" (%llu,%d)",q,a);
        puts("");fflush(stdout);
        if(chrono::duration<double>(chrono::steady_clock::now()-begin).count()>240)break;
    }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"units.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"units.cpp"),"-o",str(p/"units")],check=True)
    subprocess.run([str(p/"units")],check=True)
```
