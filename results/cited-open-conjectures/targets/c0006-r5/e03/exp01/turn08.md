```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# Independently audit the unordered classification. Generate A by five
# column sums, splitting classes of indistinguishable vertices. Recognize
# results by marked presentations of the 13 specified graphs, not by an
# isomorphism routine or the high-degree-cycle shortcut.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
using P=array<int,5>;
using U=unsigned;
using G=array<U,25>;
using Key=array<int,21>;
const int rows[3][8]={{0x0c,0x18,0x11,0x03,0x06},
 {0x38,0xa8,0x58,0x07,0x85,0x43,0xa4,0x52},
 {0x38,0xc8,0xa8,0x07,0xc1,0x45,0x32,0x16}};
const int weights[13][8]={
 {5,5,5,5,5},{5,4,1,5,4,1,1,4},{5,4,1,4,4,2,1,4},
 {5,4,1,3,4,3,1,4},{5,4,1,2,4,4,1,4},{5,4,1,1,4,5,1,4},
 {5,4,1,3,5,2,1,4},{5,4,1,2,5,3,1,4},{5,4,1,1,5,4,1,4},
 {4,4,2,4,4,2,1,4},{4,4,2,3,5,2,1,4},{5,2,3,4,5,1,1,4},
 {5,2,3,3,5,2,1,4}};
map<Key,int> known;
int pc(U x){return __builtin_popcount(x);}
void link(G& g,int a,int b){g[a]|=1u<<b;g[b]|=1u<<a;}
int tag(const P& x){
    int h=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)h=2*h+((x[i]>>j)&1);
    return h;
}
void catalog(){
    for(int fam=0;fam<13;fam++){
        vector<int> w;for(int i=0;i<8;i++)w.insert(w.end(),weights[fam][i],i);
        if(w.size()!=25)abort();
        G g={};
        for(int i=0;i<25;i++)for(int j=0;j<i;j++)
            if((rows[fam==0?0:fam<=10?1:2][w[i]]>>w[j])&1)link(g,i,j);
        for(int u=0;u<25;u++)for(int v=0;v<25;v++)
        if((g[u]>>v&1) && pc(g[u])==10 && pc(g[v])==10){
            P x={};int k=0;
            for(int i=0;i<25;i++)if(!((g[u]|g[v])>>i&1))x.at(k++)=i;
            do{
                P adj={};for(int i=0;i<5;i++)for(int j=0;j<5;j++)
                    adj[i]|=((g[x[i]]>>x[j])&1)<<j;
                Key key={};key[0]=tag(adj);
                int a=1,b=11;
                for(int i=0;i<25;i++){
                    int m=0;for(int j=0;j<5;j++)m|=((g[i]>>x[j])&1)<<j;
                    if(g[u]>>i&1)key[a++]=m;
                    if(g[v]>>i&1)key[b++]=m;
                }
                sort(key.begin()+1,key.begin()+11);sort(key.begin()+11,key.end());
                auto h=known.emplace(key,fam);
                if(!h.second && h.first->second!=fam)abort();
            }while(next_permutation(x.begin(),x.end()));
        }
    }
}
const auto deadline=chrono::steady_clock::now()+chrono::seconds(250);
bool stopped=false;
P X,p,ax,cap,bx;
int xt,e,sa,allowance,an[32],cost[32],xtouch[32],A[10],B[10],avail[32],num;
bool ind[32];vector<P> autom;
long long tables=0,marked=0,counts[13]={};

bool alpha11(const G& g,U s,int k){
    if(k==0)return true;
    while(pc(s)>=k){
        int i=__builtin_ctz(s);s&=s-1;
        if(alpha11(g,s&~g[i],k-1))return true;
    }
    return false;
}
void leaf(int sumB){
    if(sumB<sa || *min_element(bx.begin(),bx.end())==0)return;
    G g={};
    for(int i=0;i<10;i++){
        for(int j=0;j<10;j++)if(!(A[i]&B[j]))link(g,i,10+j);
        for(int j=0;j<5;j++){
            if(A[i]>>j&1)link(g,i,20+j);
            if(B[i]>>j&1)link(g,10+i,20+j);
        }
    }
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(X[i]>>j&1)link(g,20+i,20+j);
    int degsum=0;
    for(int i=0;i<25;i++){
        int d=pc(g[i]);if(d>10)return;degsum+=d;
        for(int j=0;j<i;j++)if(bool(g[i]&g[j])==bool(g[i]>>j&1))return;
    }
    if(degsum<240 || alpha11(g,(1u<<25)-1,11))return;
    Key key={};key[0]=xt;copy(A,A+10,key.begin()+1);copy(B,B+10,key.begin()+11);
    sort(key.begin()+1,key.begin()+11);sort(key.begin()+11,key.end());
    auto h=known.find(key);
    if(h==known.end()){
        printf("UNCATALOGUED marked presentation:");
        for(int a:key)printf(" %d",a);
        puts("");fflush(stdout);exit(3);
    }
    counts[h->second]++;marked++;
}
void sideB(int k,int ix,int money,int sb){
    if(k==10){leaf(sb);return;}
    for(int t=ix;t<num;t++){
        int m=avail[t];
        if(sb+(10-k)*pc(m)<sa)break;
        if(cost[m]>money)continue;
        bool ok=true;
        for(int x=0;x<5;x++)if((m>>x&1) && bx[x]>=cap[x])ok=false;
        if(!ok)continue;
        B[k]=m;
        if(m==0){fill(B+k,B+10,0);leaf(sb);continue;}
        for(int x=0;x<5;x++)bx[x]+=(m>>x)&1;
        sideB(k+1,t,money-cost[m],sb+pc(m));
        for(int x=0;x<5;x++)bx[x]-=(m>>x)&1;
    }
}
struct Group{int mask,n;};
void testA(const vector<Group>& gr){
    if(((++tables)&65535)==0 && chrono::steady_clock::now()>deadline)stopped=true;
    num=0;
    int covered[32]={};
    for(int t=0;t<32;t++){
        if(t)an[t]=an[t&(t-1)]|ax[__builtin_ctz(t)];
        if(!ind[t])continue;
        cost[t]=pc(an[t])-pc(t);
        if(cost[t]<0)return;
        if(cost[t]>allowance)continue;
        bool ok=true;
        for(int x=0;x<5;x++)if(!((t|xtouch[t])>>x&1) && !(ax[x]&~an[t]))ok=false;
        if(ok)avail[num++]=t;
    }
    for(const auto& g:gr){
        int m=g.mask,c=m|xtouch[m];
        if(!covered[m]){
            for(int i=0;i<num;i++)if(!(m&avail[i]))c|=avail[i];
            if(c!=31)return;
            covered[m]=1;
        }
    }
    int k=1;A[0]=0;
    for(const auto& g:gr)for(int j=0;j<g.n;j++)A[k++]=g.mask;
    sort(avail,avail+num,[](int s,int t){return pc(s)>pc(t);});
    bx={};B[0]=0;sideB(1,0,allowance,0);
}
void columns(int x,const vector<Group>& gr);
void split(int x,const vector<Group>& gr,int i,int need,int offset,int col,
           vector<Group>& next){
    if(stopped || need<0 || 9-offset<need)return;
    if(i==(int)gr.size()){
        if(need==0){
            // Assign bit identities afresh from the NEW group order at
            // the final column; intermediate col is not used as a label.
            if(x==4){
                ax={};int k=0;
                for(auto g:next){
                    int bits=((1<<g.n)-1)<<k;k+=g.n;
                    for(int j=0;j<5;j++)if(g.mask>>j&1)ax[j]|=bits;
                }
                testA(next);
            }else columns(x+1,next);
        }
        return;
    }
    auto [mask,n]=gr[i];
    int mx=(mask&X[x])?0:min(n,need);
    for(int h=max(0,need-(9-offset-n));h<=mx;h++){
        auto old=next.size();
        if(n-h)next.push_back({mask,n-h});
        if(h)next.push_back({mask|(1<<x),h});
        split(x,gr,i+1,need-h,offset+n,col,next);
        next.resize(old);
    }
}
void columns(int x,const vector<Group>& gr){
    vector<Group> next;next.reserve(10);
    split(x,gr,0,p[x],0,0,next);
}
void sums(int k,int s){
    if(stopped || s>25-e || s+9*(5-k)<20-e)return;
    if(k!=5){
        for(int j=1;j<=9-pc(X[k]);j++){p[k]=j;sums(k+1,s+j);}
        return;
    }
    for(auto perm:autom){
        P other;for(int i=0;i<5;i++)other[i]=p[perm[i]];
        if(other>p)return;
    }
    sa=s;allowance=s+e-20;
    for(int i=0;i<5;i++)cap[i]=10-pc(X[i])-p[i];
    columns(0,{{0,9}});
}
int main(){
    catalog();
    printf("distinct marked reference keys %zu\n",known.size());fflush(stdout);
    int finished=0;
    for(int code=0;code<1024 && !stopped;code++){
        P g={};int bit=9;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,bit--)
            if(code>>bit&1){g[i]|=1<<j;g[j]|=1<<i;}
        bool good=true;
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)
            if((g[i]>>j&1) && (g[i]&g[j]))good=false;
        if(!good)continue;
        autom.clear();P perm={0,1,2,3,4};
        do{
            P image={};
            for(int i=0;i<5;i++)for(int j=0;j<5;j++)
                image[i]|=((g[perm[i]]>>perm[j])&1)<<j;
            if(tag(image)<code){good=false;break;}
            if(image==g)autom.push_back(perm);
        }while(next_permutation(perm.begin(),perm.end()));
        if(!good)continue;
        xt=code;X=g;e=pc(code);
        for(int t=0;t<32;t++){
            xtouch[t]=0;for(int i=0;i<5;i++)if(t>>i&1)xtouch[t]|=X[i];
            ind[t]=!(t&xtouch[t]);
        }
        sums(0,0);
        if(!stopped)finished++;
        printf("X tag %d cumulative A tables %lld matched %lld complete %d\n",
               xt,tables,marked,!stopped);fflush(stdout);
    }
    printf("X graphs complete %d/14; counts by reference family:",finished);
    for(long long c:counts)printf(" %lld",c);
    puts("");
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    f, exe = p/"audit.cpp", p/"audit"
    f.write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"), "-std=c++17",
                    "-O3", str(f), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], timeout=270, check=True)

# Relabel the 24-witness by blue C5 order. Verify directly and print the
# full red edge list grouped by smaller endpoint.
masks = "1fe8000 1557600 1fe8000 1557600 1fe8000 1557600 1fe8000 1557600 1557600 aa89aa aa89aa 1557600 aa89aa aa89aa aa89aa 17655 aa89aa 17655 9ff 17655 9ff 17655 9ff 17655 9ff".split()
typ = {s:i for i,s in enumerate(("1fe8000","1557600","17655","9ff","aa89aa"))}
word = [typ[z] for i,z in enumerate(masks) if i!=1]
n = len(word)
r = [[(x-y)%5 in (2,3) for y in word] for x in word]
print("24-word", "".join(map(str,word)))
tri = sum(r[a][b] and r[b][c] and r[a][c] for a,b,c in combinations(range(n),3))
ap = sum(not (r[a][k] or r[b][k] or r[b][j] or r[c][j] or r[c][i]
              or r[d][i] or r[d][h] or r[e][h] or r[e][g] or r[f][g])
         for a,b,c,d,e,f,g,h,i,j,k in combinations(range(n),11))
print("triples", comb(n,3), "red MC3", tri, "11-sets", comb(n,11), "blue AP11", ap)
print("red edges by lower endpoint:",
      {i+1:[j+1 for j in range(i+1,n) if r[i][j]] for i in range(n-1)})
assert (tri, ap)==(0,0)
```
