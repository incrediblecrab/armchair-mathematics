```python
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess, time

# Audit the order exclusion: a gap can be rejected only after extracting
# eleven actual positions and checking all ten edges in the literal rank walk.
q1=(70,25,137,38,162,88,161,84)
q2=(98,133,26,100,164,25,137,82)
hosts=[((18,5,10,20,9),(5,5,5,5,5),(0,2))]
bases=[(0,3,7),(1,5,7),(1,2,5),(1,2,6),(2,4,6)]
hosts.extend((q1,(4,5,1,6-i,i,4,4,1),bases[i-1]) for i in range(1,6))
hosts.append((q1,(4,4,2,4,2,4,4,1),(1,2,6)))
for (i,j),base in zip([(1,1),(1,2),(2,1),(2,2),(3,1)],
                      [(2,5,7),(0,2,7),(2,5,7),(1,5,6),(2,5,6)]):
    hosts.append((q2,(4,5,5,5-i,i,5-j,j,1),base))
hosts.append(((76,196,19,145,44,208,35,42),(3,2,4,2,5,4,4,1),(4,6,7)))

src=r"""
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=unsigned;
using W=array<int,25>;
int K,wt[8],B[8],remn[8],defer;
unsigned long long roots,nodes,tests,rejects[2],dead;
bool got24;
W nearword,fullword;
constexpr int walk[11]={0,10,1,9,2,8,3,7,4,6,5};
bool checked(const W &w,int n,U set,int flip){
    if(__builtin_popcount(set)!=11 || (set>>n))abort();
    int sub[11];
    for(int k=0;k<11;k++){sub[k]=w[__builtin_ctz(set)];set&=set-1;}
    for(int k=0;k<10;k++){
        int u=sub[flip?10-walk[k]:walk[k]],v=sub[flip?10-walk[k+1]:walk[k+1]];
        if((B[u]>>v)&1)abort();
    }
    rejects[flip]++;
    return true;
}
bool reject(const W &w,int n){
    tests++;
    int L[25],R[25]; U lm[25],rm[25];
    for(int i=0;i<n;i++){L[i]=R[i]=1;lm[i]=rm[i]=1u<<i;}
    for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
        if((B[w[i]]>>w[j])&1)continue;
        int a=1+R[j],b=1+L[i];
        if(a==11)return checked(w,n,rm[j]|(1u<<i),0);
        if(b==11)return checked(w,n,lm[i]|(1u<<j),1);
        U ga=rm[j]|(1u<<i),gb=lm[i]|(1u<<j);
        if(a>L[i]){L[i]=a;lm[i]=ga;}
        if(b>R[j]){R[j]=b;rm[j]=gb;}
    }
    return false;
}
W insert(W w,int n,int v,int j){
    for(int i=n;i>j;i--)w[i]=w[i-1];
    w[j]=v;return w;
}
bool visit(const W &w,int n){
    ++nodes;
    if(n==25){fullword=w;return true;}
    if(n==24&&!got24){got24=true;nearword=w;}
    int best=-1,score=10000; U gaps=0;
    for(int v=0;v<K;v++)if(remn[v]){
        // In the balanced graph only, reserve the rightmost copy of
        // class 4 for the final insertion. This still covers every order.
        if(v==defer&&remn[v]==1&&n<24)continue;
        int lo=n;
        while(lo&&w[lo-1]!=v)--lo;
        U options=0;
        for(int j=lo;j<=n;j++)
            if(!reject(insert(w,n,v,j),n+1))options|=1u<<j;
        if(!options){dead++;return false;}
        int s=32*__builtin_popcount(options)-remn[v];
        if(s<score){score=s;gaps=options;best=v;}
    }
    if(best<0)abort();
    remn[best]--;
    while(gaps){
        int j=__builtin_ctz(gaps);gaps&=gaps-1;
        if(visit(insert(w,n,best,j),n+1))return true;
    }
    remn[best]++;return false;
}
int main(){
    if(scanf("%d%d",&K,&defer)!=2)return 2;
    for(int i=0;i<K;i++)if(scanf("%d",&B[i])!=1)return 2;
    for(int i=0;i<K;i++)if(scanf("%d",&wt[i])!=1)return 2;
    copy(wt,wt+K,remn);
    W p{};int n=0,v;
    while(scanf("%d",&v)==1){remn[v]=0;for(int j=0;j<wt[v];j++)p[n++]=v;}
    if(n!=10)return 2;
    sort(p.begin(),p.begin()+n);
    bool sat=false;
    do{
        if(lexicographical_compare(p.rbegin()+25-n,p.rend(),p.begin(),p.begin()+n))continue;
        roots++;
        if(visit(p,n)){sat=true;break;}
    }while(next_permutation(p.begin(),p.begin()+n));
    printf("%s %llu %llu %llu %llu %llu %llu\n",sat?"SAT":"EXHAUSTED",
           roots,nodes,tests,rejects[0],rejects[1],dead);
    if(sat||got24){
        int k=sat?25:24;const W &s=sat?fullword:nearword;
        printf("WORD %d",k);for(int i=0;i<k;i++)printf(" %d",s[i]);puts("");
    }
}
"""

def exact_counts(word, rows):
    n=len(word)
    E={(u,v) for u,v in combinations(range(n),2) if rows[word[u]]>>word[v]&1}
    blue=sum((u,v) in E and (v,w) in E and (u,w) in E for u,v,w in combinations(range(n),3))
    r=(0,10,1,9,2,8,3,7,4,6,5)
    walks=[tuple(tuple(sorted(e)) for e in zip(a,a[1:])) for a in (r,tuple(10-i for i in r))]
    red=[0,0]; total=0
    for s in combinations(range(n),11):
        total+=1
        for t in (0,1):
            red[t]+=all((s[i],s[j]) not in E for i,j in walks[t])
    print("literal certificate: n",n,"class word","".join(map(str,word)),"blue quotient",rows,
          "blue edges",len(E),"triples",comb(n,3),"triangles",blue,"eleven-sets",total,
          "red counts",red,flush=True)
    if n==25: print("ordered blue edges:",sorted(E),flush=True)
    assert total==comb(n,11) and (blue,*red)==(0,0,0)

tot=[0]*6
nearchecked=False
with TemporaryDirectory() as td:
    path=Path(td)/"audit.cpp"; exe=Path(td)/"audit"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(path),"-o",str(exe)],check=True)
    for gi,(rows,w,base) in enumerate(hosts):
        assert sum(w)==25 and sum(w[i] for i in base)==10
        assert not any(rows[i]>>j&1 for i in base for j in base)
        assert all((rows[i]>>j&1)==(rows[j]>>i&1) for i in range(len(w)) for j in range(len(w)))
        inp=" ".join(map(str,(len(w),4 if gi==0 else -1,*rows,*w,*base)))
        lines=subprocess.check_output([str(exe)],input=inp,text=True).splitlines()
        status,*c=lines[0].split()
        print("host",gi,status,"roots/nodes/tests/direct/reflected/dead:",*c,flush=True)
        for j,x in enumerate(c): tot[j]+=int(x)
        if len(lines)>1:
            tag,n,*s=lines[1].split()
            word=list(map(int,s))
            assert tag=="WORD" and len(word)==int(n) and all(word.count(i)<=w[i] for i in range(len(w)))
            if int(n)==25 or not nearchecked:
                exact_counts(word,rows)
                nearchecked=True
        if status=="SAT":break
print("audit totals roots/nodes/tests/direct/reflected/dead:",*tot,flush=True)
```
