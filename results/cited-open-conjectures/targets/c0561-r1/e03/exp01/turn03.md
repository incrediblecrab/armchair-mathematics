```python
import subprocess, tempfile
from pathlib import Path

# Independently close the middle-rank case, testing the stronger threshold D < 0.
# Split on coordinate 7. The two six-coordinate sections have ranks (3,4)
# and (2,3); cross-comparability forbids exactly a shared triple.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t; using V=uint64_t;
using Tr=array<V,8>;
int pc(U x){return __builtin_popcount(x);}
int pv(V x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctz(x);}
U bit(int i){return U(1)<<i;}
Tr join(const Tr&a,const Tr&b){
    Tr r;for(int j=0;j<8;j++)r[j]=a[j]|b[j];return r;
}
V full(const Tr&t){V r=~V(0);for(V v:t)r&=v;return r;}
Tr atom[64],pad,edge[32768],coedge[32768],half[2][1024];
V lev[4];
U allowE[32768],allowF[32768],mapE[720][15],mapT[720][20];
int pairs_[15],tri[20],ix[64],best=0;
array<U,4> wit{};
uint64_t reps=0,covered=0,blocks=0,leaves=0;
int deficit(const Tr &all,V high,int n){
    V low=full(all);
    return 105*(int(low&1)-n)
        +90*(pv(low&lev[1])+int(high&1))
        +70*(pv(low&lev[2])+pv(high&lev[1]))
        +42*(pv(low&lev[3])+pv(high&lev[2]));
}
V bothSmall(V shA,const Tr&b){return shA&b[0]&b[1]&b[2]&b[3];}
U move_(U x,const U*m){U r=0;for(;x;x&=x-1)r|=m[lo(x)];return r;}
void solve(U f,U p,int orbit){
    reps++;
    Tr a=join(coedge[f],join(half[0][p&1023],half[1][p>>10]));
    V shA=full(a);
    int na=pc(f)+pc(p);
    for(U e=0;e<32768;e++){
        U avail=allowE[e]&~p;
        int n0=na+pc(e), extra=pc(avail);
        covered+=uint64_t(orbit)<<extra;
        const Tr &b=edge[e];Tr ab=join(a,b);
        // Trace indicators are monotone. Each remaining member can
        // lower D by at most 105, giving an integer PB subtree certificate.
        if(deficit(ab,bothSmall(shA,b),n0)-105*extra>=best)continue;
        U l=avail&1023,h=avail>>10; int nl=pc(l);
        for(U j=h;;j=(j-1)&h){
            Tr bj=join(b,half[1][j]),abj=join(ab,half[1][j]);
            int nj=n0+pc(j);
            ++blocks;
            if(deficit(abj,bothSmall(shA,bj),nj)-105*nl<best){
                for(U k=l;;k=(k-1)&l){
                    const auto &last=half[0][k];
                    V high=shA;
                    for(int t=0;t<4;t++)high&=bj[t]|last[t];
                    int d=deficit(join(abj,last),high,nj+pc(k));
                    ++leaves;
                    if(d<best){best=d;wit={f,p,e,(j<<10)|k};}
                    if(!k)break;
                }
            }
            if(!j)break;
        }
    }
}
int main(){
    int np=0,nt=0;
    for(int s=0;s<64;s++){
        if(pc(s)==2){ix[s]=np;pairs_[np++]=s;}
        if(pc(s)==3){ix[s]=nt;tri[nt++]=s;}
        if(pc(s)>3)continue;
        V b=V(1)<<s;lev[pc(s)]|=b;int tix=0;
        for(int t=0;t<=s;t++)if((t&s)==t){
            for(int x=0;x<64;x++)if((x&s)==t)atom[x][tix]|=b;
            tix++;
        }
        for(;tix<8;tix++)pad[tix]|=b;
    }
    assert(np==15&&nt==20);
    for(auto &a:atom)a=join(a,pad);
    U all=bit(20)-1;
    edge[0]=coedge[0]=pad;allowE[0]=allowF[0]=all;
    for(int e=1;e<32768;e++){
        int i=lo(e),r=e&(e-1),x=pairs_[i];
        edge[e]=join(edge[r],atom[x]);
        coedge[e]=join(coedge[r],atom[63^x]);
        allowE[e]=allowE[r];allowF[e]=allowF[r];
        for(int j=0;j<20;j++){
            if((x&tri[j])==x)allowE[e]&=~bit(j);
            if(!(x&tri[j]))allowF[e]&=~bit(j);
        }
    }
    for(int b=0;b<2;b++){
        half[b][0]=pad;
        for(int k=1;k<1024;k++)
            half[b][k]=join(half[b][k&(k-1)],atom[tri[10*b+lo(k)]]);
    }
    array<int,6> perm={0,1,2,3,4,5};int pi=0;
    do{
        for(int x=0;x<64;x++)if(pc(x)==2||pc(x)==3){
            int y=0;for(int j=0;j<6;j++)if(x&bit(j))y|=bit(perm[j]);
            (pc(x)==2?mapE[pi]:mapT[pi])[ix[x]]=bit(ix[y]);
        }
        pi++;
    }while(next_permutation(perm.begin(),perm.end()));
    vector<char> seenE(32768),seenT(bit(20));
    int graphs=0;uint64_t labeledA=0;
    for(U f=0;f<32768;f++)if(!seenE[f]){
        vector<int> stab;
        for(int g=0;g<720;g++){
            U v=move_(f,mapE[g]);seenE[v]=1;if(v==f)stab.push_back(g);
        }
        ++graphs;fill(seenT.begin(),seenT.end(),0);
        U af=allowF[f];
        for(U p=af;;p=(p-1)&af){
            if(!seenT[p]){
                int fix=0;
                for(int g:stab){
                    U v=move_(p,mapT[g]);seenT[v]=1;fix+=(v==p);
                }
                int orb=720/fix;
                labeledA+=orb;
                solve(f,p,orb);
            }
            if(!p)break;
        }
        if(graphs%40==0){printf("graphs %d, reps %llu, best %d\n",graphs,
            (unsigned long long)reps,best);fflush(stdout);}
    }
    uint64_t expectedA=0;for(U v:allowF)expectedA+=uint64_t(1)<<pc(v);
    assert(graphs==156&&labeledA==expectedA);
    vector<int> fam;
    for(int i=0;i<15;i++){
        if(wit[0]&bit(i))fam.push_back(63^pairs_[i]);
        if(wit[2]&bit(i))fam.push_back(64|pairs_[i]);
    }
    for(int i=0;i<20;i++){
        if(wit[1]&bit(i))fam.push_back(tri[i]);
        if(wit[3]&bit(i))fam.push_back(64|tri[i]);
    }
    int h[8]={};
    for(int s=0;s<128;s++){
        bool tr[128]={};
        for(int x:fam)tr[s&x]=true;
        if(count(tr,tr+128,true)==(1<<pc(s)))h[pc(s)]++;
    }
    for(int x:fam)for(int y:fam)assert(x==y||(x&y)!=x);
    assert(105*h[0]+90*h[1]+70*h[2]+42*h[3]-105*int(fam.size())==best);
    printf("middle ranks: section reps=%llu labeled sections=%llu labeled families=%llu blocks=%llu explicit leaves=%llu min D=%d\n",
        (unsigned long long)reps,(unsigned long long)labeledA,(unsigned long long)covered,
        (unsigned long long)blocks,(unsigned long long)leaves,best);
    printf("witness masks:");for(int x:fam)printf(" %d",x);
    printf("; direct h:");for(int k:h)printf(" %d",k);puts("");
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/'middle.cpp').write_text(src)
    subprocess.run(['c++','-O3','-march=native','-std=c++17',str(p/'middle.cpp'),'-o',str(p/'middle')],check=True)
    subprocess.run([str(p/'middle')],check=True,timeout=277)
```
