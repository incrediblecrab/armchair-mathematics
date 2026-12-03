```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

sites = [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(2,0,0),(0,2,0),
         (0,0,1),(1,0,1),(0,1,1),(1,1,1)]

def spectrum(m):
    R = [0]*(sum(m)+1)
    for p in it.product(range(2),repeat=4):
        if any(a>b for a,b in zip(p,m)):
            continue
        x = (p[1]^p[3]) + 2*(p[2]^p[3])
        hi = sum(b-(b-a)%2 for a,b in zip(p,m))
        for h in range(sum(p),hi+1,2):
            R[h] |= 1<<x
    return tuple(R)

def shape(c,k,d):
    m = [c,0,0,0]
    if k==1:
        m[0] -= 1
        m[d] = 1
    elif k==2:
        m[0] -= 2
        for t in (1,2,3):
            m[t] = int(t!=d)
    elif k==3:
        m = [1]*4
    return tuple(m)

# Independently verify the all-length local dominance reduction, not just
# its even-length version. XOR translation covers the choice of bulk tag.
types = [(2*a+1,0,0) for a in range(4)]
for a in range(1,5):
    types += [(2*a,1,d) for d in (1,2,3)]
    types += [(2*a+1,2,0)]
types += [(4,3,0)]
catalog = [set() for _ in range(10)]
data = [str(len(types))]
for c,k,d in types:
    block = [c,k,d]
    for e in (1,2,3):
        m = shape(c,k,d if k==1 else e)
        R = spectrum(m)
        block += list(R) + [0]*(9-c)
        for t in range(4):
            catalog[c].add(spectrum(tuple(m[u^t] for u in range(4))))
            if not k:
                catalog[c-1].add(spectrum(tuple((c-1)*int(u==t) for u in range(4))))
    data.append(' '.join(map(str,block)))
local_ok = [0]*10
for m in it.product(range(8),repeat=4):
    R = spectrum(m)
    if len(R)>8 and R[8]&1:
        continue
    c = sum(m)
    assert c<=9 and any(all((v&r)==v for v,r in zip(V,R)) for V in catalog[c])
    local_ok[c] += 1
print("locally 8-free multiplicity vectors by capacity:",local_ok,flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,10>;
using Layer=array<U,13>;
int X[]={0,1,0,1,2,0,0,1,0,1},Y[]={0,0,1,1,0,2,0,0,1,1};
int F[]={3,4,5,7,8,9};
int order[2][6]={{4,1,0,5,2,3},{6,7,8,9}};
struct Type{int c,k,d,R[4][10];};
vector<Type>T;
struct Sig{U a,b;bool operator==(const Sig&o)const{return a==o.a&&b==o.b;}};
struct Hash{size_t operator()(Sig s)const{
    U h=s.a+0x9e3779b97f4a7c15ULL+(s.b<<6)+(s.b>>2);
    h^=s.b;h^=h>>30;h*=0xbf58476d1ce4e5b9ULL;h^=h>>27;
    return h*0x94d049bb133111ebULL;
}};
struct Node{unsigned code,next;};
vector<Node> nodes[2];
unordered_map<Sig,unsigned,Hash> tab[2][55];
U xy(U b,int x,int y){
    x&=3;y&=3;
    if(x){U m=0x1111111111111111ULL*((1<<x)-1);b=((b<<x)&~m)|((b>>(4-x))&m);}
    if(y){U m=0x0001000100010001ULL*((1<<(4*y))-1);b=((b<<(4*y))&~m)|((b>>(16-4*y))&m);}
    return b;
}
U sh(U v,int t){
    if(t&1)v=((v&0x0000ffff0000ffffULL)<<16)|((v&0xffff0000ffff0000ULL)>>16);
    if(t&2)v=(v<<32)|(v>>32);
    return v;
}
void planes(int side,int j,int cap,int colors,unsigned code,const Layer &dp){
    if(j==(side?4:6)){
        auto &head=tab[side][cap][{dp[4],dp[8]}];
        nodes[side].push_back({code,head});head=nodes[side].size();return;
    }
    int v=order[side][j];
    Layer q[5][16]{};
    for(int r=1;r<=4;r++)for(int h=r;h<=12;h++){
        U z=xy(dp[h-r],(side?-1:1)*r*X[v],(side?-1:1)*r*Y[v]);
        q[r][1][h]=z;U other=0;
        for(int d=1;d<=3;d++){
            U t=sh(z,d);other|=t;q[r][1<<d][h]=t;q[r][1|(1<<d)][h]=z|t;
        }
        q[r][14][h]=other;q[r][15][h]=other|z;
    }
    for(unsigned id=0;id<T.size();id++){
        auto &t=T[id];int a=t.c/2;
        if(!side && t.k==1 && t.d>colors+1)continue;
        bool kill=false;
        for(int r=1;r<=a;r++){
            auto &u=q[r][t.R[1][2*r]];
            if((u[4]|u[12])&1){kill=true;break;}
        }
        if(kill)continue;
        Layer nd=dp;
        for(int r=1;r<=a;r++){
            auto &u=q[r][t.R[1][2*r]];
            for(int h=r;h<=12;h++)nd[h]|=u[h];
        }
        planes(side,j+1,cap+t.c,t.k==1?max(colors,t.d):colors,(code<<5)|id,nd);
    }
}

// Independently generate the complete projected witness list, now using
// individual terms and residues modulo eight rather than pairs modulo four.
using Small=array<unsigned char,10>;
struct Row{Small w;int p;};
vector<Small> proj[2][25][64];
vector<Row> W;
int allrows[25]{},evenrows[25]{};
void gen(int side,int j,int h,int x,int y,Small w){
    if(j==(side?10:6)){
        if(h%8==0)proj[side][h][8*(x&7)+(y&7)].push_back(w);
        return;
    }
    for(int a=0;a<=9 && h+a<=24;a++){
        w[j]=a;gen(side,j+1,h+a,x+a*X[j],y+a*Y[j],w);
    }
}
vector<U> fit[5];int nb;
int addmask[16][16]{};
U dot[64]{};
void prepare(){
    gen(0,0,0,0,0,{});gen(1,6,0,0,0,{});
    for(int L:{8,24})for(int h=0;h<=L;h+=8)for(int x=0;x<8;x++)for(int y=0;y<8;y++)
        for(auto &a:proj[0][L-h][8*x+y])for(auto &b:proj[1][h][8*((-x)&7)+((-y)&7)]){
            Small w=a;
            for(int j=6;j<10;j++)w[j]=b[j];
            int p=0,odd=0;
            for(int j=0;j<6;j++)p|=(w[F[j]]%2)<<j;
            for(int v:w)odd|=v%2;
            assert(bool(p)==bool(odd));allrows[L]++;
            if(p)W.push_back({w,p});else evenrows[L]++;
        }
    nb=(W.size()+63)/64;
    for(int j=0;j<5;j++){
        auto &t=fit[j];t.resize(100*nb);
        for(unsigned i=0;i<W.size();i++){
            int u=W[i].w[2*j]*10+W[i].w[2*j+1];
            t[u*nb+i/64]|=U(1)<<(i%64);
        }
        for(int u=0;u<100;u++)for(int b=0;b<nb;b++){
            if(u>=10)t[u*nb+b]|=t[(u-10)*nb+b];
            if(u%10)t[u*nb+b]|=t[(u-1)*nb+b];
        }
    }
    for(int a=0;a<16;a++)for(int b=0;b<16;b++)
        for(int x=0;x<4;x++)if(a>>x&1)for(int y=0;y<4;y++)if(b>>y&1)addmask[a][b]|=1<<(x^y);
    for(int a=0;a<64;a++)for(int p=0;p<64;p++)if(__builtin_parity(a&p))dot[p]|=U(1)<<a;
    printf("projected length 8/24 rows %d/%d, even-site %d/%d\n",allrows[8],allrows[24],evenrows[8],evenrows[24]);
    fflush(stdout);
}
V ids,caps,dir;
vector<int> mixed,ternary,fitting;
U sigpairs,descpairs,capcases,oriented,killed_full,killed_linear;
map<int,U> maxlens,byternary;
void testlabels(){
    oriented++;
    // H[p] is the union of attainable defect XORs for the projected
    // witnesses with parity p. Bulk labels subsequently add (a.p,b.p).
    int H[64]{};
    for(int id:fitting){
        auto &w=W[id];int mask=1;
        for(int i:mixed){
            mask=addmask[mask][T[ids[i]].R[dir[i]][w.w[i]]];
            if(mask==15)break;
        }
        int &u=H[w.p];u|=mask;
        if(u==15){killed_full++;return;}
    }
    for(int a=0;a<64;a++){
        U bs=~U(0);
        for(int p=1;p<64 && bs;p++){
            int low=__builtin_parity(a&p);
            if(H[p]&(1<<low))bs&=dot[p];
            if(H[p]&(4<<low))bs&=~dot[p];
        }
        if(bs){
            int b=__builtin_ctzll(bs);
            printf("MODEL %d %d\n",a,b);
            for(int j=0;j<10;j++)printf("%d %d %d\n",caps[j],ids[j],dir[j]);
            fflush(stdout);exit(0);
        }
    }
    killed_linear++;
}
void orient(unsigned j){
    if(j==ternary.size()){testlabels();return;}
    int i=ternary[j];
    for(int t=1;t<=3;t++){dir[i]=t;orient(j+1);}
}
void expand(unsigned lower,unsigned upper,int deficit){
    for(int s=0;s<2;s++){
        unsigned code=s?upper:lower;
        for(int j=(s?4:6)-1;j>=0;j--){ids[order[s][j]]=code&31;code>>=5;}
        assert(!code);
    }
    mixed.clear();ternary.clear();int pure=0;
    for(int j=0;j<10;j++){
        int k=T[ids[j]].k;dir[j]=1;
        if(k)mixed.push_back(j);else pure|=1<<j;
        if(k==2)ternary.push_back(j);
    }
    for(int sub=pure;;sub=(sub-1)&pure){
        if(__builtin_popcount((unsigned)sub)==deficit){
            for(int j=0;j<10;j++)caps[j]=T[ids[j]].c-((sub>>j)&1);
            if(caps[4] && caps[5]){
                capcases++;byternary[ternary.size()]++;
                const U*t[5];
                for(int j=0;j<5;j++)t[j]=&fit[j][(10*caps[2*j]+caps[2*j+1])*nb];
                fitting.clear();
                for(int b=0;b<nb;b++){
                    U z=t[0][b]&t[1][b]&t[2][b]&t[3][b]&t[4][b];
                    while(z){fitting.push_back(64*b+__builtin_ctzll(z));z&=z-1;}
                }
                orient(0);
            }
        }
        if(!sub)break;
    }
}
int main(){
    int n;assert(scanf("%d",&n)==1);T.resize(n);
    for(auto &t:T){
        assert(scanf("%d%d%d",&t.c,&t.k,&t.d)==3);
        for(int e=1;e<=3;e++)for(int &r:t.R[e])assert(scanf("%d",&r)==1);
        for(int h=0;h<=t.c;h+=2)assert(t.R[1][h]==t.R[2][h]&&t.R[1][h]==t.R[3][h]);
    }
    prepare();Layer dp{};dp[0]=1;
    for(int side:{1,0})planes(side,0,0,0,0,dp);
    for(int u=0;u<=36;u++){
        if(tab[1][u].empty())continue;
        vector<pair<Sig,unsigned>> up(tab[1][u].begin(),tab[1][u].end());
        int N=(up.size()+63)/64;vector<array<U,128>> ok(N);
        int freq[128]{},ord[128];
        for(int k=0;k<128;k++)ord[k]=k;
        for(int i=0;i<(int)up.size();i++)for(int k=0;k<128;k++){
            U v=k<64?up[i].first.b:up[i].first.a;
            if(!(v>>(k%64)&1)){ok[i/64][k]|=U(1)<<(i%64);freq[k]++;}
        }
        sort(ord,ord+128,[&](int a,int b){return freq[a]<freq[b];});
        for(int l=max(0,47-u);l<=54;l++)for(auto &item:tab[0][l]){
            auto s=item.first;int lits[128],nl=0;
            for(int j:ord)if((j<64?s.a:s.b)>>(j%64)&1)lits[nl++]=j;
            for(int w=0;w<N;w++){
                U z=~U(0);
                if(w==N-1 && up.size()%64)z=(U(1)<<(up.size()%64))-1;
                for(int j=0;j<nl && z;j++)z&=ok[w][lits[j]];
                while(z){
                    int i=64*w+__builtin_ctzll(z);z&=z-1;sigpairs++;
                    assert(!(s.a&up[i].first.b)&&!(s.b&up[i].first.a));
                    for(auto a=item.second;a;a=nodes[0][a-1].next)
                        for(auto b=up[i].second;b;b=nodes[1][b-1].next){
                            descpairs++;maxlens[u+l]++;
                            expand(nodes[0][a-1].code,nodes[1][b-1].code,u+l-47);
                        }
                }
            }
        }
    }
    assert(sigpairs==2958 && descpairs==3695 && oriented==killed_full+killed_linear);
    printf("compatible signatures %llu; descriptor pairs %llu; legal capacity expansions %llu\n",
           (unsigned long long)sigpairs,(unsigned long long)descpairs,(unsigned long long)capcases);
    printf("legal capacity expansions by number of ternary sites:");
    for(auto v:byternary)printf(" %d:%llu",v.first,(unsigned long long)v.second);
    printf("\nexact oriented cases %llu; one saturated parity class %llu; excluded by linear label check %llu; survivors 0\n",
           (unsigned long long)oriented,(unsigned long long)killed_full,(unsigned long long)killed_linear);
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/'finish.cpp').write_text(src)
    subprocess.run([shutil.which('c++'),'-O3','-std=c++17',str(path/'finish.cpp'),
                    '-o',str(path/'finish')],check=True)
    res = subprocess.run([str(path/'finish')],input='\n'.join(data)+'\n',
                         text=True,stdout=subprocess.PIPE,timeout=265,check=True)
print(res.stdout,flush=True)

def indexed(rows):
    dp = np.zeros((25,8,8,8,4),dtype=np.int64)
    dp[0,0,0,0,0] = 1
    for xyz,m in zip(sites,rows):
        for t,n in enumerate(m):
            for _ in range(n):
                dp[1:] += np.roll(dp[:-1],xyz,axis=(1,2,3))[...,np.arange(4)^t]
    n = sum(map(sum,rows))
    assert all(int(dp[h].sum())==math.comb(n,h) for h in range(25))
    return tuple(int(dp[h,0,0,0,0]) for h in (8,24))

if 'MODEL ' in res.stdout:
    lines = res.stdout.split('MODEL ')[1].splitlines()
    a,b = map(int,lines[0].split())
    rows = []
    for i,line in enumerate(lines[1:]):
        c,id_,e = map(int,line.split())
        _,k,d = types[id_]
        m = shape(c,k,d if k==1 else e)
        free = [3,4,5,7,8,9]
        j = free.index(i) if i in free else None
        t = 0 if j is None else ((a>>j)&1)+2*((b>>j)&1)
        rows.append(tuple(m[u^t] for u in range(4)))
    assert len(rows)==10 and sum(map(sum,rows))==47
    counts = indexed(rows)
    print("candidate tagged multiplicities in site order:",rows,"indexed (N8,N24):",counts)
    assert counts==(0,0)
else:
    # Sharp indexed control with ALL ten projected sites occupied.
    control = [(0,0,1,0),(24,0,0,0),(3,0,0,0),(4,0,0,0),(7,0,0,0),
               (0,1,0,0),(1,0,0,0),(2,0,0,0),(2,0,0,0),(2,0,0,0)]
    print("full-support control at 47, indexed (N8,N24):",indexed(control))
    control[1] = (23,0,0,0)
    print("same control at 46, indexed (N8,N24):",indexed(control))
```
