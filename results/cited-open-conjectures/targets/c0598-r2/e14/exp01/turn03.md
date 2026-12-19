```python
import subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
int wt(int t){return __builtin_popcount((unsigned)t);}
int G[12],n;
void edge(int x,int y){G[x]|=1<<y;G[y]|=1<<x;}
void base(){fill(G,G+12,0);for(int i=0;i<6;i++)edge(i,(i+1)%6);}
void add(int x,int root,int t){edge(x,root);for(int j=0;j<6;j++)if(t>>j&1)edge(x,j);}
bool path(int x,int avail,int left){
    if(left==1)return true;
    for(int q=G[x]&avail;q;q&=q-1){
        int y=__builtin_ctz(q);
        if(path(y,avail&~G[x]&~(1<<y),left-1))return true;
    }
    return false;
}
bool ok(){for(int x=0;x<n;x++)if(path(x,((1<<n)-1)^(1<<x),6))return false;return true;}
int rel[2][64][64],ranker[64],act[12][64],D[14],F[14],countv[6];
int na,nb,ea,eb,budget,ae,stab;
using Side=array<int,7>;
vector<int>T;
long long results[7],firsts,show;
Side side(int off,int d){
    Side s;
    for(int j=0;j<7;j++)s[j]=ranker[act[d][F[off+j]]];
    sort(s.begin(),s.end());return s;
}
int ins(int i,int t){
    int need=0,deg=1+wt(t);
    for(int j=0;j<i;j++){
        int r=rel[(i>=7)!=(j>=7)][F[j]][t];
        if(!r)return -1;
        if(r==2){
            if(D[j]>=7||++deg>7)return -1;
            need|=1<<j;
        }
    }
    for(int j=0;j<6;j++)if((t>>j&1)&&countv[j]>=5)return -1;
    for(int j=0;j<6;j++)countv[j]+=t>>j&1;
    for(int j=0;j<i;j++)D[j]+=need>>j&1;
    D[i]=deg;F[i]=t;return need;
}
void undo(int i,int t,int need){
    for(int j=0;j<6;j++)countv[j]-=t>>j&1;
    for(int j=0;j<i;j++)D[j]-=need>>j&1;
}
void gen(int i,int start,int e){
    if(i==7){
        Side x=side(0,0);
        int ss=0;
        for(int d=0;d<12;d++){Side y=side(0,d);if(y<x)return;if(y==x)ss|=1<<d;}
        stab=ss;ae=e;firsts++;
        if(eb){int v=ins(7,0);if(v>=0){gen(8,0,0);undo(7,0,v);}}
        else {
            for(int k=0;k<(int)T.size();k++){
                int t=T[k],c=wt(t)-2;
                if(nb*c>budget-ae)break;
                int v=ins(7,t);if(v>=0){gen(8,k,c);undo(7,t,v);}
            }
        }
        return;
    }
    if(i==14){
        if(ea==eb && e<ae)return;
        if(ea==1 && eb==1 && ae+e<3)return;
        Side x=side(0,0),y=side(7,0);
        for(int d=0;d<12;d++){
            Side z=side(7,d);
            if((stab>>d&1)&&z<y)return;
            if(ea==eb && e==ae && (z<x || (z==x && side(0,d)<y)))return;
        }
        results[ae+e]++;
        if(++show<=8){
            printf("survivor %d,%d e=%d:",ea,eb,ae+e);
            for(int j=0;j<14;j++)printf(" %d",F[j]);puts("");
        }
        return;
    }
    int lim=i<7?(ea==eb?budget/2:budget):budget-ae;
    for(int k=start;k<(int)T.size();k++){
        int t=T[k],cost=wt(t)-2;
        if(e+(i<7?7-i:14-i)*cost>lim)break;
        int v=ins(i,t);
        if(v>=0){gen(i+1,k,e+cost);undo(i,t,v);}
    }
}
int main(){
    for(int t=0;t<64;t++)for(int d=0;d<12;d++)for(int i=0;i<6;i++)
        if(t>>i&1)act[d][t]|=1<<((d%6+(d<6?i:6-i))%6);
    for(int t=1;t<64;t++){
        base();n=8;add(7,6,t);
        if(ok()){assert(wt(t)>=2);T.push_back(t);}
    }
    sort(T.begin(),T.end(),[](int a,int b){return wt(a)==wt(b)?a<b:wt(a)<wt(b);});
    for(int k=0;k<(int)T.size();k++)ranker[T[k]]=1+k;
    auto all=T;all.push_back(0);
    for(int s:all)for(int t:all)for(int c=0;c<=1;c++){
        base();n=10;add(8,6,s);add(9,6+c,t);
        if(ok())rel[c][s][t]|=1;
        edge(8,9);if(ok())rel[c][s][t]|=2;
    }
    printf("legal nonempty single footprints: %zu\n",T.size());
    for(ea=0;ea<=1;ea++)for(eb=ea;eb<=1;eb++){
        na=7-ea;nb=7-eb;budget=30-2*(na+nb);
        fill(results,results+7,0);firsts=show=0;
        if(ea){int v=ins(0,0);assert(v==0);gen(1,0,0);undo(0,0,v);}
        else gen(0,0,0);
        printf("empty counts %d,%d; first-side orbits %lld; glued orbits by excess:",ea,eb,firsts);
        for(int e=(ea==1&&eb==1?3:0);e<=budget;e++)printf(" %d:%lld",e,results[e]);
        puts("");fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"cycle.cpp"
    p.write_text(src)
    exe=Path(d)/"cycle"
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
