```python
from pathlib import Path
from tempfile import mkdtemp
from functools import cache
from itertools import combinations, product
from collections import Counter
from math import gcd
import subprocess

w = Path(mkdtemp(prefix="h37r3_"))
src = w/"r3.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct H {int n=0,l=0; array<int,8> h{};};
int k,N,d[3],E,K[37][37]; vector<H> v[37];
void gen(H a,int hi) {
    if(a.n) v[a.n].push_back(a);
    if(a.l==k) return;
    for(int x=1;x<=min(hi,N-a.n);x++) {
        H b=a;b.h[b.l++]=x;b.n+=x;gen(b,x);
    }
}
int main() {
    for(int x=1;x<=36;x++) for(int y=1;y<=36;y++) {
        K[x][y]=36;
        for(int q=1;q<=36;q++) if(36%q==0)
            K[x][y]=min(K[x][y],q*((x+q-1)/q+(y+q-1)/q-1));
    }
    for(k=3;k<=8;k++) {
        N=37-k;
        for(auto& a:v) a.clear();
        gen(H{},N);
        for(d[0]=k;3*d[0]<=36;d[0]++)
        for(d[1]=d[0];d[0]+2*d[1]<=36;d[1]++)
        for(d[2]=d[1];(E=36-d[0]-d[1]-d[2])>=0;d[2]++) {
            int cap[3],b[3];
            for(int i=0;i<3;i++) {
                b[i]=min(k,d[i]-k+1);
                cap[i]=min(E+b[i],36-d[i]-max(d[(i+1)%3],d[(i+2)%3]));
                if(d[i]==k)cap[i]=min(cap[i],gcd(k-1,36));
            }
            for(int n0=1;n0<=cap[0];n0++) for(int n1=1;n1<=cap[1];n1++) {
                int n[3]={n0,n1,N-n0-n1};
                if(n[2]<1||n[2]>cap[2])continue;
                bool ok=true;
                for(int i=0;i<3;i++) for(int j=i+1;j<3;j++)
                    if((d[i]==d[j] && n[i]>n[j])||n[i]+n[j]-k>36-d[i]-d[j])ok=false;
                if(!ok)continue;
                vector<const H*> vs[3];
                for(int i=0;i<3;i++)for(auto& a:v[n[i]])
                    if(a.l<=b[i] && a.n-a.l<=E)vs[i].push_back(&a);
                for(auto A:vs[0]) for(auto B:vs[1]) for(auto C:vs[2]) {
                    const H* h[3]={A,B,C};
                    if((d[0]==d[1] && n[0]==n[1] && A->h>B->h) ||
                       (d[1]==d[2] && n[1]==n[2] && B->h>C->h))continue;
                    int lb[16]={};
                    for(int i=0;i<3;i++)for(int j=i+1;j<3;j++) {
                        int z[16]={};
                        for(int s=0;s<h[i]->l;s++) for(int t=0;t<h[j]->l;t++)
                            z[s+t]=max(z[s+t],K[h[i]->h[s]][h[j]->h[t]]);
                        for(int u=2*k-2;u>=0;u--) {
                            z[u]=max(z[u],z[u+1]);
                            lb[u]=max(lb[u],z[u]-(d[3-i-j]>=u+1));
                        }
                    }
                    int total=accumulate(lb,lb+2*k-1,0);
                    if(total>E)continue;
                    cout<<k<<" "<<d[0]<<" "<<d[1]<<" "<<d[2]<<" "<<E<<" "
                        <<total<<" "<<lb[0];
                    for(auto a:h) {
                        cout<<" ";
                        for(int j=0;j<a->l;j++)cout<<(j?",":"")<<a->h[j];
                    }
                    cout<<"\n";
                }
            }
        }
    }
}
''')
subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(w/"r3")],check=True)
with (w/"profiles.txt").open("w") as f:
    subprocess.run([str(w/"r3")],stdout=f,check=True)
divs = tuple(q for q in range(1,37) if 36%q==0)
pairs = ((0,1),(0,2),(1,2))
rays = ((1,0),(0,1),(-1,-1))
def direction(x,y):
    return y*pow(x,-1,37)%37 if x%37 else 37
internal = {direction(*v) for v in rays}

# Anchor x_i is one actual height on ray i. Every stabilizer of the ratio
# set contributes an entire coset around the ACTUAL ratio x_j/x_i.
@cache
def cosmask(pair,q,shift):
    i,j = pairs[pair]
    v,u = rays[i],rays[j]
    mask=0
    for b in range(shift,shift+36,36//q):
        t=pow(2,b,37)
        z=direction(t*u[0]-v[0],t*u[1]-v[1])
        if z not in internal:
            mask |= 1<<z
    return mask

@cache
def anchored_min(orders):
    a,b,c=orders
    return min((cosmask(0,a,u% (36//a)) | cosmask(1,b,v% (36//b)) |
                cosmask(2,c,(v-u)% (36//c))).bit_count()
               for u in range(36) for v in range(36))

@cache
def options(a,b,U):
    return tuple(q for q in divs if q*((a+q-1)//q+(b+q-1)//q-1)<=U)

@cache
def anchor_possible(sizes,B):
    U=B+1
    qs=[options(sizes[i],sizes[j],U) for i,j in pairs]
    for orders in product(*qs):
        # If 2q>U the entire ratio set is the anchor coset, so both
        # input sets are confined to corresponding cosets of order q.
        caps=[36,36,36]
        for (i,j),q in zip(pairs,orders):
            if 2*q>U:
                caps[i]=gcd(caps[i],q)
                caps[j]=gcd(caps[j],q)
        if all(a<=c for a,c in zip(sizes,caps)) and anchored_min(orders)<=B:
            return True
    return False

rows = [line.split() for line in (w/"profiles.txt").read_text().splitlines()]
counts=Counter()
frac=Counter()
remaining=[]
examples={}
for row in rows:
    k,d0,d1,d2,E,total,lb1=map(int,row[:7])
    h=tuple(tuple(map(int,x.split(","))) for x in row[7:])
    sizes=tuple(a[0] for a in h)
    B=E-total+lb1
    counts[k]+=1
    num_forced=sum(1 not in options(sizes[i],sizes[j],B+1) for i,j in pairs)
    frac[k,num_forced]+=1
    if anchor_possible(sizes,B):
        remaining.append(" ".join(row))
        examples.setdefault(k,(row,B))
    else:
        frac[k,4]+=1
print("independent canonical r3 counts:",sorted(counts.items()))
assert [counts[k] for k in range(3,9)]==[24215,4498,812,151,27,0]
print("k | 0,1,2,3 pairs necessarily periodic | excluded by simultaneous anchor cosets | remaining")
for k in range(3,9):
    print(k,[frac[k,n] for n in range(4)],frac[k,4],counts[k]-frac[k,4])
(w/"after_anchor.txt").write_text("\n".join(remaining)+"\n")
print("sample remaining for each k:",examples)
print("workspace",w)
```
