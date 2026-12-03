```python
from itertools import product
from collections import Counter
import os, subprocess, tempfile
import numpy as np

# Fix m independent disjoint within-layer pairs of W. After one choice
# from each pair, the remaining n=16-2m points supply j=8-m or 7-m
# choices. Every distinct balanced j-sum requires a different cube center.
# Compute which remaining layer profiles can fit BOTH center bounds from
# turn 8. Enumerate actual caps of n<=8 up to affine basis normalization.
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
using B=__uint128_t;
inline int pop(B x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int m,n,r,N,pw[10],sel[8],cm[2],thresholds[2],idx[2][256],label[6561],rotateid[6561],minimum1[2187];
B take[2][6561];
unsigned char bad[9][9][8],ev[2187][2187],ban[2187];
int coords[2187][7],ss[256],used[2187];
long long cases;
inline int add(int x,int y,int sign){
    int z=0;
    for(int i=0;i<r;i++)z+=((6+sign*(coords[x][i]+coords[y][i]))%3)*pw[i];
    return z;
}
void evalcap(){
    cases++;
    for(int b=1;b<(1<<n);b++){
        int i=__builtin_ctz(b);
        ss[b]=add(ss[b&(b-1)],sel[i],1);
    }
    B reps[2]={0,0};
    for(int g=0;g<2;g++){
        fill(used,used+N,0);
        for(int b=0;b<(1<<n);b++)if(idx[g][b]>=0 && !used[ss[b]]++){
            reps[g]|=B(1)<<idx[g][b];
        }
    }
    for(int h=0;h<N;h++){
        int w=0;
        for(int i=0;i<n;i++)w+=pw[i]*ev[h][sel[i]];
        for(int t=0;t<3;t++,w=rotateid[w]){
            int c=label[w]/9,a=label[w]%9;
            if(!bad[c][a][r] && pop(reps[0]&take[0][w])<=thresholds[0]
               && pop(reps[1]&take[1][w])<=thresholds[1])bad[c][a][r]=1;
        }
    }
}
void dfs(int d,int lo){
    if(d==n){evalcap();return;}
    for(int x=lo;x<N;x++){
        if(ban[x] || (d==r+1 && x!=minimum1[x]))continue;
        int newban[9];newban[0]=x;
        for(int i=0;i<d;i++)newban[i+1]=add(x,sel[i],-1);
        for(int i=0;i<=d;i++)ban[newban[i]]++;
        sel[d]=x;dfs(d+1,x+1);
        for(int i=0;i<=d;i++)ban[newban[i]]--;
    }
}
int main(){
    pw[0]=1;for(int i=1;i<10;i++)pw[i]=3*pw[i-1];
    for(m=4;m<=6;m++){
        n=16-2*m;cases=0;
        thresholds[0]=(m==4?7:m==5?3:1);
        thresholds[1]=(m==4?11:m==5?1:0);
        for(auto& q:bad)for(auto& t:q)fill(t,t+8,0);
        for(int g=0;g<2;g++){
            cm[g]=0;
            for(int b=0;b<(1<<n);b++)
                idx[g][b]=__builtin_popcount((unsigned)b)==8-g-m?cm[g]++:-1;
        }
        for(int w=0;w<pw[n];w++){
            int t[3]={},v[8],z=0,sum=0;
            for(int i=0;i<n;i++){
                v[i]=w/pw[i]%3;t[v[i]]++;sum+=v[i];
                z+=(v[i]+1)%3*pw[i];
            }
            rotateid[w]=z;label[w]=9*t[0]+t[1];
            for(int g=0;g<2;g++){
                B q=0;
                for(int b=0;b<(1<<n);b++)if(idx[g][b]>=0){
                    int s=sum;
                    for(int i=0;i<n;i++)if(b>>i&1)s+=v[i];
                    if(s%3==0)q|=B(1)<<idx[g][b];
                }
                take[g][w]=q;
            }
        }
        for(r=(n==4?2:3);r<n;r++){
            N=pw[r];
            for(int x=0;x<N;x++)for(int i=0;i<r;i++)coords[x][i]=x/pw[i]%3;
            for(int h=0;h<N;h++)for(int x=0;x<N;x++){
                int v=0;for(int i=0;i<r;i++)v+=coords[x][i]*coords[h][i];ev[h][x]=v%3;
            }
            for(int x=0;x<N;x++){
                vector<int> v(r+1);
                int s=0;for(int i=0;i<r;i++){v[1+i]=coords[x][i];s+=v[1+i];}
                v[0]=(1+3*r-s)%3;sort(v.begin(),v.end());
                int best=N;
                do{
                    int y=0;for(int i=0;i<r;i++)y+=v[i+1]*pw[i];
                    best=min(best,y);
                }while(next_permutation(v.begin(),v.end()));
                minimum1[x]=best;
            }
            fill(ban,ban+N,0);
            sel[0]=0;for(int i=1;i<=r;i++)sel[i]=pw[i-1];
            for(int i=0;i<=r;i++){
                ban[sel[i]]++;
                for(int j=0;j<i;j++)ban[add(sel[i],sel[j],-1)]++;
            }
            dfs(r+1,0);
        }
        printf("C %d %lld\n",m,cases);
        for(int c=0;c<=n;c++)for(int a=0;a<=n-c;a++)for(int r=2;r<n;r++)
            if(bad[c][a][r])printf("B %d %d %d %d %d\n",m,c,a,n-c-a,r);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"restcaps")
    subprocess.run(["c++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    out=subprocess.check_output([exe],text=True,timeout=185)
bad={m:{} for m in (4,5,6)}
for row in out.splitlines():
    tag,*z=row.split()
    if tag=="C":
        print("m, normalized remaining cap configurations:",*z,flush=True)
    else:
        m,c,a,b,r=map(int,z)
        bad[m].setdefault((c,a,b),set()).add(r)
for m in bad:
    print("m",m,"remaining layer profiles not excluded by joint center capacities:",
          len(bad[m]),"of",(18-2*m)*(17-2*m)//2,flush=True)

# Certified independent-pair quotas: L_i is the span of layer i's
# differences. Rado's independent transversal criterion gives m_i
# independent differences from L_i iff every subset I has rank >= sum m_i.
# They can be taken from DISJOINT pairs provided 2*m_i<=p_i. Indeed,
# in exterior algebra two overlapping edge differences can be replaced
# by a linear combination of wedges on the three perfect matchings of
# their three vertices plus an unused fourth vertex (determinant 2).
# Each replacement increases the number of used vertices in that layer.
A=np.array([[0,1,-1],[1,0,1],[1,-1,0]],dtype=int)
det=int(A[0,1]*(A[1,2]*A[2,0]-A[1,0]*A[2,2])
        +A[0,2]*(A[1,0]*A[2,1]-A[1,1]*A[2,0]))
assert det%3!=0

def minrank(n):
    return next(i for i,cap in enumerate((1,2,4,9,20)) if n<=cap)
excluded={(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles=[(c,a,b) for c in range(16) for a in range(17-c)
          for b in [16-c-a] if a>=b and (a-b)%3==0 and (c,a,b) not in excluded]
for r in range(4,8):
    total=Counter()
    closed=[]
    left_by_s=Counter()
    for p in profiles:
        possible=0
        for s in range(max(0,r-(sum(v>0 for v in p)-1)),r):
            # s = rank of the sum of the three within-layer direction spaces.
            quotas=[]
            for q in product(*(range(v//2+1) for v in p)):
                m=sum(q)
                if m not in bad or m>s: continue
                rem=tuple(x-2*y for x,y in zip(p,q))
                br=bad[m].get(rem,set())
                # The remaining cap cannot have affine rank above r.
                if any(t<=r for t in br): continue
                quotas.append(tuple(sum(q[i] for i in range(3) if j>>i&1)
                                    for j in range(8)))
            for x,y,z in product(*(range(minrank(v),min(s,max(0,v-1))+1) for v in p)):
                for xy,xz,yz in product(range(max(x,y),min(s,x+y)+1),
                                        range(max(x,z),min(s,x+z)+1),
                                        range(max(y,z),min(s,y+z)+1)):
                    D=(0,x,y,xy,z,xz,yz,s)
                    if any(D[i]+D[j]<D[i|j]+D[i&j] for i in range(8) for j in range(i)): continue
                    if any(all(u<=v for u,v in zip(q,D)) for q in quotas):
                        total["excluded"]+=1
                    else:
                        total["open"]+=1
                        left_by_s[s]+=1; possible+=1
        if not possible: closed.append(p)
    print("W affine rank",r,"within-layer rank functions",dict(total),
          "open by s",dict(left_by_s),"completely excluded profiles",closed,flush=True)
```
