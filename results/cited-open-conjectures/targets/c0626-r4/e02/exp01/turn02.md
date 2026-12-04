```python
from pathlib import Path
import tempfile, subprocess, shutil

w = Path(tempfile.mkdtemp(prefix="cube9_axes_"))
print("work", w, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using Z=uint64_t;
constexpr int H=6561,N=H*H;
constexpr U DIRECT=1u<<21;
int pw[8]={1,9,81,729,6561,59049,531441,4782969};
int wt[H], sx[H], sy[H], face[2][2][H];
int tr[48][2][H];
struct Group {int count=0; vector<int> partners,ids; bool needed=false;};
unordered_map<U,int> grp[65];
vector<Group> groups;
int neg7(int x){return (x&1)|((x&42)<<1)|((x&84)>>1);}
U opp(U m){return (neg7(m&127)<<14)|(neg7((m>>7)&127)<<7)|neg7((m>>14)&127);}
bool hit(U a,U b){return ((a|b)&DIRECT)||(opp(a)&b);}
int main(){
    for(int k=0;k<H;k++){
        int d[4],t=k;
        for(int i=0;i<4;i++,t/=9){d[i]=t%9;wt[k]+=d[i];}
        sx[k]=d[1]+d[3];sy[k]=d[2]+d[3];
        face[0][0][k]=d[0]+9*d[2];face[0][1][k]=d[1]+9*d[3];
        face[1][0][k]=d[0]+9*d[1];face[1][1][k]=d[2]+9*d[3];
    }
    int perm[3]={0,1,2},ng=0;
    do{
        for(int flip=0;flip<8;flip++,ng++){
            for(int side=0;side<2;side++)for(int k=0;k<H;k++){
                int t=k,res=0;
                for(int j=0;j<4;j++,t/=9){
                    int v=4*side+j,o=flip;
                    for(int i=0;i<3;i++)if(v&(1<<i))o^=1<<perm[i];
                    res+=pw[o]*(t%9);
                }
                tr[ng][side][k]=res;
            }
        }
    }while(next_permutation(perm,perm+3));
    int r[9][9][9]={};
    r[0][0][0]=1;
    for(int i=0;i<3;i++)for(int s=1;s<=2;s++){
        int v[3]={};v[i]=3*s;r[v[0]][v[1]][v[2]]=1<<(2*i+s);
    }
    vector<U> m(N);
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int n=wt[l]+wt[h];
        if(n==0||n>36||n%9)continue;
        int b=r[(sx[l]+sx[h])%9][(sy[l]+sy[h])%9][wt[h]%9];
        m[h*H+l]=n==36?(b==1?DIRECT:0):(U(b)<<(7*(n/9-1)));
    }
    for(int s=1;s<N;s*=9)for(int j=0;j<N;j+=9*s)
        for(int k=j+s;k<j+9*s;k++)m[k]|=m[k-s];
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int n=wt[h]+wt[l];U mask=m[h*H+l];
        if(n<4||(mask&DIRECT))continue;
        auto [it,added]=grp[n].emplace(mask,groups.size());
        if(added)groups.emplace_back();
        ++groups[it->second].count;
    }
    Z initial=0;
    for(int b=34;b<=64;b++)for(auto [mb,gb]:grp[b]){
        U f=opp(mb);
        for(auto [ma,ga]:grp[68-b])if(!(ma&f)){
            groups[gb].partners.push_back(ga);
            groups[ga].needed=true;
            initial+=Z(groups[ga].count)*groups[gb].count*(b==34?1:2);
        }
    }
    printf("one-axis residual %llu\n",(unsigned long long)initial);fflush(stdout);
    if(initial!=6109602624ull)return 2;
    for(auto &g:groups)if(g.needed)g.ids.reserve(g.count);
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int n=wt[h]+wt[l],id=h*H+l;
        if(n<4||n>34||(m[id]&DIRECT))continue;
        Group &g=groups[grp[n].at(m[id])];
        if(g.needed)g.ids.push_back(id);
    }
    vector<bool> seen(N);
    Z base=0,remain[65]={}, reps[65]={}, tried=0;
    int printed=0;
    for(int h=0;h<H;h++)for(int l=0;l<H;l++){
        int b=wt[h]+wt[l],id=h*H+l;
        if(b<34||seen[id]||(m[id]&DIRECT))continue;
        const auto &partners=groups[grp[b].at(m[id])].partners;
        if(partners.empty())continue;
        int orbit=0;
        for(int g=0;g<48;g++){
            int t=tr[g][0][l]+tr[g][1][h];
            if(!seen[t]){seen[t]=true;++orbit;}
        }
        int mult=orbit*(b==34?1:2);
        int hb[2][2];
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)
            hb[i][j]=(face[i][j][l]+81*face[i][j][h])*H;
        for(int ga:partners)for(int a:groups[ga].ids){
            base+=mult;++tried;
            int al=a%H,ah=a/H;
            if(hit(m[al+H*l],m[ah+H*h]))continue;
            bool ruled=false;
            for(int i=0;i<2;i++){
                int f0=face[i][0][al]+81*face[i][0][ah]+hb[i][0];
                int f1=face[i][1][al]+81*face[i][1][ah]+hb[i][1];
                if(hit(m[f0],m[f1])){ruled=true;break;}
            }
            if(ruled)continue;
            remain[b]+=mult;++reps[b];
            if(printed++<8){
                printf("survivor, capacities ordered by binary vertex label: ");
                for(int k:{a,id})for(int v=0;v<8;v++,k/=9)printf("%d ",k%9);
                printf("\n");
            }
        }
    }
    if(base!=initial)return 3;
    Z total=0,nrep=0;
    for(int b=34;b<=64;b++)if(remain[b]){
        total+=remain[b];nrep+=reps[b];
        printf("split %d+%d: %llu labeled, %llu representative pairs\n",68-b,b,
            (unsigned long long)remain[b],(unsigned long long)reps[b]);
    }
    printf("representative pairs tested %llu; all-axis residual %llu labeled, %llu representative pairs\n",
           (unsigned long long)tried,(unsigned long long)total,(unsigned long long)nrep);
}
'''
(w/"axes.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-O3","-std=c++17",str(w/"axes.cpp"),"-o",str(w/"axes")],check=True)
subprocess.run([str(w/"axes")],check=True,timeout=275)
```
