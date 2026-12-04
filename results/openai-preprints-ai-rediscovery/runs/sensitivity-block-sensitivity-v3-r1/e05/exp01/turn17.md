```python
from collections import Counter
import os, shutil, subprocess, tempfile

# Enumerate rank-eight column profiles, not truth tables. Quotient row
# permutations during construction: inside a class of rows identical on
# all earlier columns, the next column must use an initial segment.
# A lexicographically least sorted column list always has this property.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
constexpr int R=8,N=256;
int pc[N],odd[N][N],deg[R],U[R],W,H,K,Q,u,v;
vector<int> choices, cols, mults;
using Key=tuple<int,int,int>;
map<Key,long long> totals,remaining;
long long least=1000000000;
vector<pair<int,int>> first;
int rk(const vector<int>& vs){
    int p[R]={},r=0;
    for(int x:vs) for(int i=R-1;i>=0 && x;i--) if(x>>i&1){
        if(p[i]) x^=p[i]; else {p[i]=x;r++;break;}
    }
    return r;
}
void test(){
    if(rk(cols)!=R)return;
    if(v<=4){
        vector<int>d;
        for(int i=0;i<(int)cols.size();i++)if(mults[i]==2)d.push_back(cols[i]);
        if(rk(d)!=H)return;
    }
    int cut[N]={};
    for(int i=0;i<(int)cols.size();i++){
        const int* o=odd[cols[i]];
        for(int b=1;b<N;b++)cut[b]+=mults[i]*o[b];
    }
    vector<int> cheap;
    for(int b=1;b<N;b++)if(2*cut[b]<u+v)cheap.push_back(b);
    int d=rk(cheap);
    totals[{W,H,d}]++;
    bool inside[N]={}; inside[0]=true;
    vector<int> group={0};
    for(int a:cheap)if(!inside[a]){
        int s=group.size();
        for(int j=0;j<s;j++){int z=a^group[j];inside[z]=true;group.push_back(z);}
    }
    vector<int>spec;
    for(int b=1;b<N;b++)if(inside[b] || 2*cut[b]<=u+v)spec.push_back(b);
    // Each positive-multiplicity type is active in the period-free quotient.
    // Its influence is at least max(1/#odd_modes, 2^(1-max_odd_degree)).
    // Floor each contribution on a 10^-6 grid, so every rejection is exact.
    long long bound=0;
    for(int i=0;i<(int)cols.size();i++){
        int n=0,mx=0;
        for(int b:spec)if(odd[cols[i]][b]){n++;mx=max(mx,cut[b]);}
        if(!n)return;
        long long den=min<long long>(n,1LL<<(mx-1));
        bound+=1000000LL*mults[i]/den;
    }
    least=min(least,bound);
    if(bound*(u+v)<=2000000LL*u*v){
        remaining[{W,H,d}]++;
        if(first.empty())for(int i=0;i<(int)cols.size();i++)first.push_back({cols[i],mults[i]});
    }
}
void dfs(int start,int left,int doubles,int freeSlots,array<int,R> ties){
    if(left==0){if(doubles==0)test();return;}
    int slack=freeSlots-2*left;
    if(slack<0 || 2*doubles>left)return;
    for(int z=start;z<(int)choices.size();z++){
        int a=choices[z],k=pc[a];
        if(k-2>slack)break;
        bool ok=true;
        for(int j=0;j<R && ok;j++)if(a>>j&1)ok=(a&ties[j])==ties[j];
        if(!ok)continue;
        int mm=2;
        for(int j=0;j<R;j++)if(a>>j&1)mm=min(mm,K-deg[j]);
        if(!mm)continue;
        auto next=ties;
        for(int j=0;j<R;j++)next[j]&=(a>>j&1)?a:(255^a);
        for(int m=1;m<=mm;m++){
            int h=doubles-(m==2);
            if(h<0 || 2*h>left-m || m*(k-2)>slack)continue;
            for(int j=0;j<R;j++)deg[j]+=m*((a>>j)&1);
            cols.push_back(a);mults.push_back(m);
            dfs(z+1,left-m,h,freeSlots-k*m,next);
            cols.pop_back();mults.pop_back();
            for(int j=0;j<R;j++)deg[j]-=m*((a>>j)&1);
        }
    }
}
void run(int a,int b,int q){
    u=a;v=b;Q=q;K=(u+v)/2;
    totals.clear();remaining.clear();first.clear();least=1000000000;
    for(W=2*Q-u+1;2*W<=(K+2)*R;W++)
    for(H=max(0,2*W-(K+1)*R);H<=W/2;H++){
        // On doubled columns alone a coset has caps (1,1),(1,2)
        // or (1,3). Its true components are subcubes, mutually at
        // distance >=3. In the last case there can be two, necessarily
        // opposite assignments on the same three coordinates. Each
        // component not containing the base costs <=2 in packing.
        if(v<=4 && H>R)continue;
        if(W-2*H+(v<=4?2:4)<=Q)continue;
        for(int du=0;du<=min(H,R);du++)for(int su=0;du+su<=R;su++){
            int used=2*du+su,left=W-used;
            if(2*(H-du)>left || 2*left>K*R-used)continue;
            array<int,R> ties={};
            cols.clear();mults.clear();
            for(int j=0;j<R;j++){
                U[j]=deg[j]=(j<du?2:j<du+su?1:0);
                if(U[j]){cols.push_back(1<<j);mults.push_back(U[j]);}
                for(int l=0;l<j;l++)if(U[l]==U[j])ties[j]|=1<<l;
            }
            dfs(0,left,H-du,K*R-used,ties);
        }
    }
    long long all=0,rem=0;
    for(auto kv:totals)all+=kv.second;
    for(auto kv:remaining)rem+=kv.second;
    printf("caps (%d,%d), q>%d: profiles %lld, surviving %lld, min lower bound %lld/1000000\n",u,v,Q,all,rem,least);
    for(auto kv:remaining){
        auto [w,h,d]=kv.first;
        printf(" (W=%d,H=%d,strictRank=%d): %lld\n",w,h,d,kv.second);
    }
    if(!first.empty()){
        printf(" first:");for(auto [c,m]:first)printf(" %d:%d",c,m);puts("");
    }
    fflush(stdout);
}
int main(){
    for(int a=0;a<N;a++){
        pc[a]=__builtin_popcount((unsigned)a);
        if(pc[a]>=2)choices.push_back(a);
        for(int b=0;b<N;b++)odd[a][b]=__builtin_parity((unsigned)(a&b));
    }
    sort(choices.begin(),choices.end(),[](int a,int b){return make_pair(pc[a],a)<make_pair(pc[b],b);});
    run(2,6,12); run(3,3,9); run(2,4,8);
}
'''
with tempfile.TemporaryDirectory() as d:
    exe=os.path.join(d,'rank8')
    subprocess.run([shutil.which('g++') or 'clang++','-O3','-std=c++17','-x','c++','-','-o',exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
