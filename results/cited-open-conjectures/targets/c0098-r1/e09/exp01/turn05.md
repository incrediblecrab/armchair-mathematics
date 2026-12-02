```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, gcd, lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

# Regenerate inputs in this run: sandbox files do not persist across turns.
with TemporaryDirectory() as tmp:
    src = Path(tmp)/"r.cpp"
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
    if(a.n)v[a.n].push_back(a);
    if(a.l==k)return;
    for(int x=1;x<=min(hi,N-a.n);x++){H b=a;b.h[b.l++]=x;b.n+=x;gen(b,x);}
}
int main(){
    for(int x=1;x<=36;x++)for(int y=1;y<=36;y++){
        K[x][y]=36;
        for(int q=1;q<=36;q++)if(36%q==0)
            K[x][y]=min(K[x][y],q*((x+q-1)/q+(y+q-1)/q-1));
    }
    for(k=3;k<=8;k++){
        N=37-k;for(auto&a:v)a.clear();gen(H{},N);
        for(d[0]=k;3*d[0]<=36;d[0]++)
        for(d[1]=d[0];d[0]+2*d[1]<=36;d[1]++)
        for(d[2]=d[1];(E=36-d[0]-d[1]-d[2])>=0;d[2]++){
            int cap[3],b[3];
            for(int i=0;i<3;i++){
                b[i]=min(k,d[i]-k+1);
                cap[i]=min(E+b[i],36-d[i]-max(d[(i+1)%3],d[(i+2)%3]));
                if(d[i]==k)cap[i]=min(cap[i],gcd(k-1,36));
            }
            for(int a=1;a<=cap[0];a++)for(int b1=1;b1<=cap[1];b1++){
                int n[3]={a,b1,N-a-b1};if(n[2]<1||n[2]>cap[2])continue;
                bool ok=true;
                for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)
                    if((d[i]==d[j]&&n[i]>n[j])||n[i]+n[j]-k>36-d[i]-d[j])ok=false;
                if(!ok)continue;
                vector<const H*> vs[3];
                for(int i=0;i<3;i++)for(auto&h:v[n[i]])if(h.l<=b[i]&&h.n-h.l<=E)vs[i].push_back(&h);
                for(auto A:vs[0])for(auto B:vs[1])for(auto C:vs[2]){
                    const H* h[3]={A,B,C};
                    if((d[0]==d[1]&&n[0]==n[1]&&A->h>B->h)||
                       (d[1]==d[2]&&n[1]==n[2]&&B->h>C->h))continue;
                    int lb[16]={};
                    for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
                        int z[16]={};
                        for(int s=0;s<h[i]->l;s++)for(int t=0;t<h[j]->l;t++)
                            z[s+t]=max(z[s+t],K[h[i]->h[s]][h[j]->h[t]]);
                        for(int u=2*k-2;u>=0;u--){
                            z[u]=max(z[u],z[u+1]);
                            lb[u]=max(lb[u],z[u]-(d[3-i-j]>=u+1));
                        }
                    }
                    int total=accumulate(lb,lb+2*k-1,0);if(total>E)continue;
                    cout<<k<<" "<<d[0]<<" "<<d[1]<<" "<<d[2]<<" "<<E<<" "<<E-total+lb[0];
                    for(auto t:h){cout<<" ";for(int s=0;s<t->l;s++)cout<<(s?",":"")<<t->h[s];}cout<<"\n";
                }
            }
        }
    }
}
''')
    exe = Path(tmp)/"r"
    subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    data = subprocess.check_output([str(exe)],text=True)

rows=[]
for line in data.splitlines():
    a=line.split()
    k,d0,d1,d2,E,B=map(int,a[:6])
    h=tuple(tuple(map(int,x.split(","))) for x in a[6:])
    rows.append((k,(d0,d1,d2),E,h,(*sorted(t[0] for t in h),B)))
assert [sum(row[0]==k for row in rows) for k in range(3,9)]==[24215,4498,812,151,27,0]

P=37
ALL=(1<<36)-1
div=tuple(q for q in range(1,37) if 36%q==0)
pairs=((0,1),(0,2),(1,2))
rays=((1,0),(0,1),(-1,-1))
def direction(x,y):
    return y*pow(x,-1,37)%37 if x%37 else 37
internal={direction(*v) for v in rays}
CM={}
for t,(i,j) in enumerate(pairs):
    v,u=rays[i],rays[j]
    dz=[direction(pow(2,e,37)*u[0]-v[0],pow(2,e,37)*u[1]-v[1]) for e in range(36)]
    assert len(set(dz))==36 and dz[18] in internal
    for q in div:
        CM[t,q]=tuple(sum(1<<dz[b] for b in range(e%(36//q),36,36//q) if dz[b] not in internal)
                      for e in range(36))
@cache
def anchor_lb(qs):
    a,b,c=(CM[i,q] for i,q in enumerate(qs))
    return min((a[x]|b[y]|c[(y-x)%36]).bit_count() for x in range(36) for y in range(36))
@cache
def opts(x,y,U):
    return tuple(q for q in div if q*((x+q-1)//q+(y+q-1)//q-1)<=U)
def rot(m,t):
    return ((m<<t)|(m>>(36-t))) & ALL
@cache
def bits(m):
    return tuple(i for i in range(36) if m>>i&1)
def union(ms):
    out=0
    for m in ms:out|=m
    return out
@cache
def representatives(n,g,c,rs):
    step=36//g
    cosets=[sum(1<<t for t in range(s,36,step)) for s in range(0,step,36//c)]
    out=set()
    for chosen in combinations(cosets,(n+g-1)//g):
        v=sum(chosen)
        if all(len({x%(36//q) for x in bits(v)})<=u for q,u in rs):
            out.add(min(rot(v,e) for e in range(0,36,36//c)))
    return tuple(sorted(out))
@cache
def translates(m):
    return tuple(sorted({rot(m,t) for t in range(36)}))
@cache
def star(m,t,q):
    lookup=CM[t,q]
    return tuple(union(lookup[(x-a)%36] for a in bits(m)) for x in range(36))
class Limit(Exception):pass

def third(A,B,n,base,budget,dl):
    groups={}
    for i,(a,b) in enumerate(zip(A,B)):
        m=(a|b)&~base
        if (m|base).bit_count()<=budget:groups[m]=groups.get(m,0)|(1<<i)
    room=budget-base.bit_count()
    items=sorted(groups.items(),key=lambda z:(z[0].bit_count(),-z[1].bit_count()))
    def dfs(items,n,m,selected):
        if time.monotonic()>dl:raise Limit
        while True:
            free=0;rest=[];avail=0
            for z,g in items:
                x=m|z
                if x==m:free|=g
                elif x.bit_count()<=room:rest.append((z,g));avail+=g.bit_count()
            selected|=free;n-=free.bit_count()
            if n<=0:return selected
            if avail<n:return 0
            z,g=rest[0];items=rest[1:]
            yes=dfs(items,n-g.bit_count(),m|z,selected|g)
            if yes:return yes
    return dfs(items,n,0,0)

@cache
def prepare(key):
    *ns,B=key
    U=B+1
    choices=[]
    for qs in product(*(opts(ns[i],ns[j],U) for i,j in pairs)):
        if anchor_lb(qs)>B:continue
        qq=[[0]*3 for _ in ns];cap=[36]*3;rs=[[] for _ in ns]
        for (i,j),q in zip(pairs,qs):
            qq[i][j]=qq[j][i]=q
            for u,v in ((i,j),(j,i)):
                b=U//q+1-(ns[v]+q-1)//q
                rs[u].append((q,b))
                if b==1:cap[u]=gcd(cap[u],q)
        if any(n>c for n,c in zip(ns,cap)):continue
        valid=True
        for (i,j),q in zip(pairs,qs):
            multiple=lcm(cap[i],cap[j])
            if multiple%q or (ns[i]+ns[j]>multiple and q!=multiple):valid=False
            if (ns[i]==cap[i] and q%cap[i]) or (ns[j]==cap[j] and q%cap[j]):valid=False
        if not valid:continue
        g=[gcd(*(qq[i][j] for j in range(3) if j!=i)) for i in range(3)]
        assert all(c%x==0 for c,x in zip(cap,g))
        num=[comb(c//s,(n+s-1)//s) for c,s,n in zip(cap,g,ns)]
        perm=min(permutations(range(3)),key=lambda t:num[t[0]]*num[t[1]]*(36//cap[t[1]]))
        i,j,h=perm
        choices.append((num[i]*num[j]*(36//cap[j]),perm,qq,cap,rs,g,num))
    return sorted(choices,key=lambda a:a[0])

def search(key,seconds):
    *ns,B=key
    dl=time.monotonic()+seconds
    skipped=False
    try:
        for est,perm,qq,cap,rs,g,num in prepare(key):
            i,j,h=perm
            if est>90000 or max(num[i],num[j])>5000:
                skipped=True;continue
            aa=representatives(ns[i],g[i],cap[i],tuple(rs[i]))
            bb=representatives(ns[j],g[j],cap[j],tuple(rs[j]))
            for a in aa:
                ab=star(a,0,qq[i][j]);ac=star(a,1,qq[i][h])
                for b0 in bb:
                    for b in translates(b0):
                        if time.monotonic()>dl:raise Limit
                        base=union(ab[x] for x in bits(b))
                        if base.bit_count()>B:continue
                        c=third(ac,star(b,2,qq[j][h]),ns[h],base,B,dl)
                        if c:
                            H=[0]*3
                            for u,v in zip(perm,(a,b,c)):
                                H[u]=sum(1<<x for x in bits(v)[:ns[u]])
                            measured=union(star(H[i],t,1)[x] for t,(i,j) in enumerate(pairs) for x in bits(H[j])).bit_count()
                            assert measured<=B
                            return "YES",(tuple(bits(v) for v in H),measured)
    except Limit:skipped=True
    return ("OPEN" if skipped else "NO"),None

freq=Counter(row[-1] for row in rows)
keys={row[-1] for row in rows}
start=time.monotonic()
ans={key:("NO",None) for key in keys if not prepare(key)}
print("distinct support signatures",len(keys),"after exact-stabilizer/anchor necessities",len(keys)-len(ans),flush=True)
for k in range(8,2,-1):
    todo=sorted({row[-1] for row in rows if row[0]==k and row[-1] not in ans},
                key=lambda key:(-freq[key],key))
    for key in todo:
        left=238-(time.monotonic()-start)
        if left<=0:break
        ans[key]=search(key,min(left,1.3 if k>=5 else .28))
    subset=[row for row in rows if row[0]==k]
    print("k",k,"level-one status",dict(Counter(ans.get(key,("OPEN",None))[0] for _,d,E,h,key in subset)),
          "all-singleton profiles",dict(Counter(ans.get(key,("OPEN",None))[0] for _,d,E,h,key in subset if all(len(a)==1 for a in h))),
          flush=True)
    if k>=5:
        print("non-NO signatures",[(key,ans.get(key,("OPEN",))[0]) for key in sorted({s[-1] for s in subset})
                                   if ans.get(key,("OPEN",))[0]!="NO"][:50],flush=True)
    for _,d,E,h,key in subset:
        status,w=ans.get(key,("OPEN",None))
        if status=="YES" and all(len(a)==1 for a in h):
            print("actual singleton example",k,d,E,h,"sorted sizes,allowance",key,"exponents and exact count",w,flush=True)
            break
print("seconds",round(time.monotonic()-start,2))
```
