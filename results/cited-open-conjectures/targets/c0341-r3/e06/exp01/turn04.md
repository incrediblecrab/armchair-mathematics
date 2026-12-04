```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Every eligible partial profile extends to a complete profile on the SAME
# terminals. For a missing pair choose an even length E in [2,g-1] with
# g-shortest_odd <= E <= shortest_even (infinite distances impose no bound).
# The two old opposite-parity distances sum to at least g. Thus adding E and
# g-E preserves odd girth. On a clique the exact conditions are the triangle
# inequalities for p, plus perimeter <= g on every triple.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Clock=chrono::steady_clock;
const int N=8;
int k,B,M,g,nmax,L[N][N],nm;
int masks[35],splitmask[35],bad[35];
U compat[5][35],full;
unordered_set<U> seen[N+1];
long long total[N+1],failures[N+1];
Clock::time_point start;
double budget;
bool stop=false;

bool color(int n,int used,int split,array<U,N> dom) {
    if(used==(1<<n)-1) return true;
    int v=-1,sz=100;
    for(int i=0;i<n;i++) if(!(used>>i&1)){
        int s=__builtin_popcountll(dom[i]);
        if(s<sz){v=i;sz=s;}
    }
    U a=dom[v];
    while(a){
        int z=__builtin_ctzll(a); a&=a-1;
        if(bad[z]&~split) continue;
        auto d=dom; bool ok=true;
        for(int i=0;i<n;i++) if(i!=v && !(used>>i&1)){
            d[i]&=compat[L[v][i]][z];
            if(!d[i]){ok=false;break;}
        }
        if(ok && color(n,used|(1<<v),split|splitmask[z],d)) return true;
    }
    return false;
}
bool colored(int n){
    array<U,N> d;d.fill(full);
    return color(n,0,0,d);
}
void print_obstruction(int n){
    cout<<"first integral failure K"<<n<<" labels lex:";
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)cout<<" "<<L[i][j];
    cout<<endl;
    int old[N][N];
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)old[i][j]=L[i][j];
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        L[i][j]=L[j][i]=0;
        if(colored(n))L[i][j]=L[j][i]=old[i][j];
    }
    cout<<"greedily minimal integral obstruction (i,j,p):";
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(L[i][j])
        cout<<" ("<<i<<","<<j<<","<<L[i][j]<<")";
    cout<<endl;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)L[i][j]=old[i][j];
}
// Canonical encoding: order vertices by distance histogram, and minimize
// the edge string over all orders within equal-histogram blocks.
int hist[N],ord[N];
U canonical(int n,int pos,U key){
    if(pos==n)return key;
    int end=pos+1;
    while(end<n && hist[ord[end]]==hist[ord[pos]])end++;
    U best=~U(0);
    do{
        U v=key;
        for(int j=pos;j<end;j++)for(int i=0;i<j;i++)
            v=(v<<2)|(L[ord[i]][ord[j]]-1);
        best=min(best,canonical(n,end,v));
    }while(next_permutation(ord+pos,ord+end));
    return best;
}
void extend(int n);
void accept(int n){
    // Isomorph-free coverage: some vertex with maximal histogram can always
    // be the newly added one, and its deletion occurs at the preceding level.
    for(int i=0;i<n;i++){
        hist[i]=0;ord[i]=i;
        for(int j=0;j<n;j++)if(j!=i) hist[i]+=1<<(3*(L[i][j]-1));
    }
    if(hist[n-1]!=*max_element(hist,hist+n))return;
    sort(ord,ord+n,[](int a,int b){return hist[a]!=hist[b]?hist[a]<hist[b]:a<b;});
    if(!seen[n].insert(canonical(n,0,0)).second)return;
    ++total[n];
    if(!colored(n)){
        if(++failures[n]==1)print_obstruction(n);
    }
    if(!(total[n]%100000))cout<<"progress k="<<k<<" n="<<n<<" classes="<<total[n]
                               <<" failures="<<failures[n]<<endl;
    if(n<nmax)extend(n);
}
void spokes(int n,int j){
    if(stop)return;
    if(j==n){accept(n+1);return;}
    int lo=1,hi=B;
    for(int i=0;i<j;i++){
        int a=L[n][i],b=L[j][i];
        lo=max(lo,abs(a-b)); hi=min({hi,a+b,g-a-b});
    }
    for(int p=lo;p<=hi && !stop;p++){
        L[n][j]=L[j][n]=p;
        spokes(n,j+1);
    }
}
void extend(int n){
    if(chrono::duration<double>(Clock::now()-start).count()>budget){stop=true;return;}
    spokes(n,0);
}
int main(int argc,char**argv){
    k=atoi(argv[1]);nmax=atoi(argv[2]);budget=atof(argv[3]);
    B=k+1;M=2*k+1;g=M+2;start=Clock::now();
    for(int t=0;t<(1<<M);t++)if(__builtin_popcount((unsigned)t)==k)masks[nm++]=t;
    full=(U(1)<<nm)-1;
    for(int i=0;i<nm;i++){
        int a=masks[i],h=0;
        for(int u=0;u<M;u++)for(int v=u+1;v<M;v++,h++){
            if(((a>>u)^(a>>v))&1)splitmask[i]|=1<<h;
            if(!(a>>u&1)&&(a>>v&1))bad[i]|=1<<h;
        }
        compat[0][i]=full;
        for(int j=0;j<nm;j++){
            int d=__builtin_popcount((unsigned)(a^masks[j]))/2;
            for(int p=1;p<=B;p++)if(p-1<=d&&d<=p)compat[p][i]|=U(1)<<j;
        }
    }
    accept(1);
    for(int n=1;n<=nmax;n++)cout<<"k="<<k<<" n="<<n<<" metric classes="<<total[n]
        <<" not integrally colorable on complete core="<<failures[n]<<endl;
    cout<<(stop?"PARTIAL":"EXHAUSTIVE")<<" seconds="
        <<chrono::duration<double>(Clock::now()-start).count()<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    cc = shutil.which("g++") or shutil.which("clang++")
    p = Path(d)
    (p/"metrics.cpp").write_text(src)
    subprocess.run([cc,"-std=c++17","-O3","-o",str(p/"metrics"),str(p/"metrics.cpp")],
                   check=True)
    for k,n,budget in [(2,8,55),(3,7,130)]:
        subprocess.run([str(p/"metrics"),str(k),str(n),str(budget)],check=True)
```
