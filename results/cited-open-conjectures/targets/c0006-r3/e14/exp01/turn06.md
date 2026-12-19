```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess

def ap(b):
    R=[1]*len(b)
    for i in range(len(b)-2,-1,-1):
        L=1
        z=b[i]>>(i+1)
        while z:
            bit=z&-z
            j=i+bit.bit_length()
            L,R[j]=max(L,1+R[j]),max(R[j],1+L)
            if L>=6:return True
            z-=bit
    return False

def rows(w,c):
    o=[*range(c,len(w)),*range(c)]
    return [sum(1<<j for j,y in enumerate(o)
                if (x<y and w[x]>=w[y]) or (y<x and w[y]>=w[x])) for x in o]

prefix={()}
for ones in combinations(range(10),5):
    w=tuple(int(i in ones) for i in range(10))
    if any(2*sum(w[:i])>i for i in range(11)):continue
    for c in range(11):
        if not ap(rows(w,c)):
            s=w[:c]+(2,)+w[c:]
            prefix.update(s[:i] for i in range(1,12))
P=list(combinations(range(4),2))
def words(w=(),cnt=(0,)*4,proj=((),)*6,c=None):
    if len(w)==20 and c is not None:
        yield w,c
        return
    for a in range(5):
        if a==4 and c is not None:continue
        if a<4 and (cnt[a]==5 or (a and cnt[a]==cnt[a-1])):continue
        pp=tuple(z+((2 if a==4 else int(a==y)),) if a in (4,x,y) else z
                 for z,(x,y) in zip(proj,P))
        if not all(z in prefix for z in pp):continue
        if a==4:yield from words(w,cnt,pp,len(w))
        else:
            ct=list(cnt);ct[a]+=1
            yield from words(w+(a,),tuple(ct),pp,c)

direction=[[0]*28 for _ in range(28)]
data=[]
for w,c in words():
    b=rows(w,c)
    if sum(max(0,z.bit_count()-7) for z in b)>8 or ap(b):continue
    p=20-c
    lo=(1<<p)-1
    base=[(z&lo)|((z&~lo)<<1) for z in b];base.insert(p,0)
    slots=[]
    for t in range(22):
        low=(1<<t)-1
        v=p+(t<=p)
        tmp=[(z&low)|((z&~low)<<1) for z in base];tmp.insert(t,0)
        interior=sum(1<<j for j in range(min(v,t)+1,max(v,t)))
        exterior=((1<<22)-1)^interior^(1<<v)^(1<<t)
        for side,s in enumerate((interior,exterior)):
            a=tmp.copy();z=s|(1<<v);a[t]=z
            while z:
                bit=z&-z;a[bit.bit_length()-1]|=1<<t;z-=bit
            if sum(max(0,z.bit_count()-7) for z in a)>8 or ap(a):continue
            for l in range(7):
                for mid in range(7-l):
                    u=v+l+mid*(v>t);x=t+l+mid*(t>v)
                    direction[u][x]|=1<<side
            # Return the covered vertices to their 21-base indices.
            slots.append((t,(s&low)|((s>>(t+1))<<t)))
    assert len({t for t,s in slots})==len(slots)
    data.append((p,base,slots))
assert len(data)==2170 and all(d!=3 for row in direction for d in row)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint32_t;
using I=long long;
constexpr int N=28;
constexpr U ALL=(1u<<N)-1;
U bit(int i){return 1u<<i;}
int pop(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
U upper(int i){return ALL&-(2u<<i);}
U rightofmin(U x){return x?ALL&-(2u<<(idx(x))):0;}
U leftofmax(U x){return x?(bit(31-__builtin_clz(x))-1):0;}
U arc[N][N],cover[N][N],impossible[N];
int dirs[N][N];
struct G{U b[N]={},r[N]={};};
struct Word{int p;array<U,21>base;vector<pair<int,U>> sl;};
vector<Word> words;
int pos[21],slot[28],m;
I leaves,pass,ref[12],freehist[379],at[28],ph[28];
bool added;
void imply(U a[],int i,U z){
    z&=~a[i];
    if(!z)return;
    added=true;a[i]|=z;
    for(;z;z&=z-1)a[idx(z)]|=bit(i);
}
void outer(const U a[],U f[5][N]){
    for(int i=0;i<N;i++)f[0][i]=upper(i);
    for(int t=1;t<5;t++){
        U seen=0;
        for(int i=0;i<N;i++){
            U z=f[t-1][i]&a[i];
            f[t][i]=upper(i)&(t%2?seen:leftofmax(z));
            seen|=z;
        }
    }
}
int reduce(G& g,int anchor){
    for(;;){
        added=false;
        for(int i=0;i<N;i++)if(g.b[i]&g.r[i])return 1;
        // Exact blue interval DP in edge form: outer and inner parts of
        // the five-edge left-start path, with the tested edge left free.
        U f[5][N],s[N];outer(g.b,f);
        for(int i=0;i<N;i++)s[i]=upper(i);
        for(int t=4;t>=0;t--){
            U seen=0;
            for(int i=N-1;i>=0;i--){
                U z=s[i]&f[t][i];
                if(z&g.b[i])return 2;
                imply(g.r,i,z);
                U w=s[i]&g.b[i];
                s[i]=upper(i)&(t%2?seen:rightofmin(w));
                seen|=w;
            }
        }
        // Clockwise directed paths of exactly three edges on complementary
        // arcs are forbidden. Five-edge paths also force their chord blue.
        U three[N]={},five[N]={};
        for(int u=0;u<N;u++){
            U z=g.r[u];
            for(int t=2;t<=5 && z;t++){
                U q=0;
                for(;z;z&=z-1){int x=idx(z);q|=g.r[x]&arc[x][u];}
                z=q;
                if(t==3){
                    three[u]=z;
                    for(U k=z&(bit(u)-1);k;k&=k-1)
                        if(three[idx(k)]&bit(u))return 3;
                }
            }
            five[u]=z;
        }
        for(int i=0;i<N;i++){
            if(five[i]&g.r[i])return 3;
            imply(g.b,i,five[i]);
        }
        int lo[N],avail[N],sum=0;
        U poss[N];
        for(int i=0;i<N;i++){
            poss[i]=ALL&~(bit(i)|g.r[i]);
            avail[i]=pop(poss[i]);
            bool high=i<anchor || (g.b[i]&impossible[i]);
            lo[i]=max(7+int(high),pop(g.b[i]));
            if(avail[i]<lo[i] || (i==anchor && lo[i]!=7))return 4;
            sum+=lo[i];
        }
        if(sum>2*m)return 4;
        for(int i=0;i<N;i++){
            int cap=i==anchor?7:lo[i]+2*m-sum;
            if(pop(g.b[i])==cap)imply(g.r,i,poss[i]&~g.b[i]);
            if(avail[i]==lo[i])imply(g.b,i,poss[i]);
            if(min(cap,avail[i])==7){
                imply(g.r,i,impossible[i]);
                for(U k=g.b[i];k;k&=k-1){
                    int j=idx(k);
                    if(!dirs[i][j])return 4;
                    imply(g.b,j,g.r[i]&cover[i][j]);
                    imply(g.b,i,g.r[j]&cover[i][j]);
                }
            }
        }
        // Monotonicity of the four peels bounds their number of occupied
        // lines using just the still-possible blue cells.
        for(int i=0;i<N;i++)poss[i]=upper(i)&~g.r[i];
        outer(poss,f);
        int ub=0;U must[N]={};
        for(int t=0;t<4;t++){
            U seen=0,mult=0;
            for(int i=0;i<N;i++){
                U z=f[t][i]&poss[i];
                if(t%2){
                    ub+=bool(z);
                    if(z && !(z&(z-1)))must[i]|=z;
                }else{mult|=seen&z;seen|=z;}
            }
            if(!(t%2)){
                ub+=pop(seen);
                for(int i=0;i<N;i++)must[i]|=seen&~mult&f[t][i]&poss[i];
            }
        }
        if(ub<m)return 5;
        if(ub==m)for(int i=0;i<N;i++)imply(g.b,i,must[i]);
        if(!added)return 0;
    }
}
void leaf(const Word& w){
    int a=pos[w.p];
    if(a>2*m-196)return;
    ++leaves;++at[a];G g;
    for(int i=0;i<21;i++){
        int u=pos[i];
        if(i!=w.p)imply(g.r,a,bit(u));
        for(U k=w.base[i]&upper(i);k;k&=k-1)imply(g.b,u,bit(pos[idx(k)]));
    }
    for(int x=0;x<N;x++)if(slot[x]>=0){
        imply(g.b,a,bit(x));
        for(U k=w.sl[slot[x]].second;k;k&=k-1)imply(g.b,x,bit(pos[idx(k)]));
    }
    int r=reduce(g,a);++ref[r];
    if(!r){
        ++pass;++ph[a];int n=0;
        for(int i=0;i<N;i++)n+=pop(upper(i)&~(g.b[i]|g.r[i]));
        ++freehist[n];
    }
}
void insert(const Word& w,int i,int k,int s){
    if(i==21 && k==7){leaf(w);return;}
    if(s<int(w.sl.size()) && w.sl[s].first==i && k<7){
        slot[i+k]=s;insert(w,i,k+1,s);
    }
    if(i<21 && (k==7 || (s<int(w.sl.size()) && w.sl.back().first>i))){
        pos[i]=i+k;slot[i+k]=-1;
        insert(w,i+1,k,s+(s<int(w.sl.size()) && w.sl[s].first==i));
    }
}
int main(){
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)assert(scanf("%d",&dirs[i][j])==1);
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){
        U z=0;for(int x=(i+1)%N;x!=j;x=(x+1)%N)z|=bit(x);
        arc[i][j]=z;
        U inside=(bit(max(i,j))-1)&upper(min(i,j));
        if(!dirs[i][j])impossible[i]|=bit(j);
        cover[i][j]=dirs[i][j]==1?inside:ALL&~(inside|bit(i)|bit(j));
    }
    int p,n;
    while(scanf("%d%d",&p,&n)==2){
        Word w;w.p=p;
        for(auto& x:w.base)assert(scanf("%u",&x)==1);
        for(int j=0;j<n;j++){int t;U z;assert(scanf("%d%u",&t,&z)==2);w.sl.emplace_back(t,z);}
        words.push_back(w);
    }
    auto start=chrono::steady_clock::now();
    for(m=102;m>=98;m--){
        leaves=pass=0;fill(ref,ref+12,0);fill(at,at+28,0);fill(ph,ph+28,0);fill(freehist,freehist+379,0);
        for(const auto& w:words)if(w.p<=2*m-196)insert(w,0,0,0);
        printf("m=%d first-anchor contexts %lld, surviving %lld; reasons overlap/AP/MC/degree/peel:",m,leaves,pass);
        for(int i=1;i<=5;i++)printf(" %lld",ref[i]);
        printf("\nby first anchor tested/surviving:");
        for(int i=0;i<=2*m-196;i++)printf(" %lld/%lld",at[i],ph[i]);
        printf("\nfree edge histogram:");
        for(int n=0;n<=378;n++)if(freehist[n])printf(" %d:%lld",n,freehist[n]);
        printf("\nelapsed %.2f\n",chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
    }
}
'''
with TemporaryDirectory(prefix="anchorclosure_",dir=".") as d:
    f=Path(d)/"closure.cpp";f.write_text(cpp)
    exe=f.with_suffix("").resolve()
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    lines=[" ".join(map(str,row)) for row in direction]
    for p,b,sl in data:
        lines.append(" ".join(map(str,[p,len(sl),*b,*(x for z in sl for x in z)])))
    subprocess.run([str(exe)],input="\n".join(lines)+"\n",text=True,check=True,timeout=275)
```
