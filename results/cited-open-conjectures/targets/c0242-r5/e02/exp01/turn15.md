```python
from math import comb, gcd
from itertools import product
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from collections import defaultdict, Counter
import subprocess
from sympy import primerange

# Independent whole-size rerun: classify by endpoint values and first
# deviating reflected pair. No list of exclusions from earlier runs is used.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
struct P {int x,y;};
P add(P a,P b,int p){int x=a.x+b.x,y=a.y+b.y;return {x>=p?x-p:x,y>=p?y-p:y};}
P minusP(P a,P b,int p){return add(a,{b.x?p-b.x:0,b.y?p-b.y:0},p);}
U key(P z,int p){return U(z.x*p+z.y);}
U hashk(U x){x^=x>>16;x*=0x7feb352dU;return x^(x>>15);}
struct Part{int seg;U div,mod;vector<P> tab;};
struct S{
    int p,a,b,h,mask; P target; bool ready=false;
    vector<P> c; vector<Part> parts; vector<int> head,link; vector<U> keys;
};
vector<S> ss; vector<pair<int,int>> seg; vector<U> code,p3;
L want,live,work,limit,slots; bool cut;
chrono::steady_clock::time_point deadline;

vector<P> sums(S& s,int a,int b){
    vector<P> v(p3[b-a]);
    for(int j=a;j<b;++j){
        int f=int(p3[j-a]);
        for(int i=0;i<2*f;++i)v[i+f]=add(v[i],s.c[j],s.p);
    }
    return v;
}
void prepare(int g){
    auto& s=ss[g];
    if(s.ready)return;
    if((slots+=p3[s.h-s.a])>10500000){cut=true;return;}
    s.ready=true;
    for(int t=0;t<2*g;++t){
        for(int j=seg[t].first;j<seg[t].second;j+=6){
            int b=min(seg[t].second,j+6);
            s.parts.push_back({t,p3[j-seg[t].first],p3[b-j],sums(s,j,b)});
        }
    }
    auto v=sums(s,s.a,s.h);
    int h=1;while(h<(int)v.size())h*=2;
    s.mask=h-1;s.head.assign(h,-1);s.keys.resize(v.size());s.link.resize(v.size());
    for(int i=0;i<(int)v.size();++i){
        U k=key(v[i],s.p);int b=hashk(k)&s.mask;
        s.keys[i]=k;s.link[i]=s.head[b];s.head[b]=i;
    }
}
void descend(int,int);
void stream(int g,int root,int j,P z,U w){
    if(cut||live==want||(root>=0&&((live>>root)&1)))return;
    S& s=ss[g];
    if(j<s.b){
        U f=p3[j-s.h];P c=s.c[j];
        stream(g,root,j+1,z,w);
        z=add(z,c,s.p);stream(g,root,j+1,z,w+f);
        stream(g,root,j+1,add(z,c,s.p),w+2*f);
        return;
    }
    ++work;
    if(work>limit||(!(work&65535)&&chrono::steady_clock::now()>=deadline)){cut=true;return;}
    U k=key(minusP(s.target,z,s.p),s.p);
    for(int i=s.head[hashk(k)&s.mask];i>=0;i=s.link[i]){
        if(s.keys[i]!=k)continue;
        int r=root;
        if(!g){
            U v=U(i);r=0;if(!v){v=w;r=s.h;}
            if(!v)continue;
            while(v%3==0){++r;v/=3;}
            if(!((want>>r)&1)||((live>>r)&1))continue;
        }
        code[2*g]=i;code[2*g+1]=w;descend(g+1,r);
        if(cut||live==want||(root>=0&&((live>>root)&1)))return;
    }
}
void descend(int g,int r){
    if(g==(int)ss.size()){live|=L(1)<<r;return;}
    prepare(g);if(cut)return;
    S& s=ss[g];P z={0,0};
    for(auto& t:s.parts)z=add(z,t.tab[(code[t.seg]/t.div)%t.mod],s.p);
    stream(g,r,s.h,z,0);
}
int main(){
    int ns,ms;cin>>ns>>want>>ms>>limit;
    p3={1};for(int i=0;i<20;++i)p3.push_back(3*p3.back());
    int last=0;
    for(int g=0;g<ns;++g){
        S s;int h;cin>>s.p>>s.b>>h>>s.target.x>>s.target.y;
        s.a=last;s.h=last+h;
        if(h<=0||h>14||s.b-s.h>20||s.h>s.b)return 2;
        s.c.resize(s.b);for(P& p:s.c)cin>>p.x>>p.y;
        seg.push_back({last,s.h});seg.push_back({s.h,s.b});
        last=s.b;ss.push_back(move(s));
    }
    code.resize(2*ns);deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    descend(0,-1);cout<<cut<<" "<<live<<" "<<work<<"\n";
}
"""

def exact_suffix(n,u,cap):
    e=(n&1)^u
    m=(n-1)//2 if u else n//2
    V=[]; c=1
    for j in range(m+1):
        z=n-2*j
        x=(-c if j&1 else c)*z**e
        V.append((x,x*z*z,1 if 2*j==n else 2))
        c=c*(n-j)//(j+1)
    target=tuple(sum(v[i] for v in V) for i in (0,1)) if u else (0,0)
    if u: assert target!=(0,0)
    H=[None]*(m+2);g=T=U=0
    lx=ly=hx=hy=0
    H[-1]=(g,T,U,lx,hx,ly,hy)
    for i in reversed(range(m+1)):
        x,y,d=V[i]
        lx+=min(0,d*x);hx+=max(0,d*x);ly+=min(0,d*y);hy+=max(0,d*y)
        if g:
            h=gcd(g,x); f=g//h; v=x//h; w=y//h
            b=pow(v,-1,f) if f>1 else 0
            U=gcd(f*U,f*(w-v*T))
            T=(1-b*v)*T+b*w
            if U:T%=U
            g=h
        else:
            assert x
            g=abs(x);T=y//x
        H[i]=(g,T,U,lx,hx,ly,hy)
    def allowed(x,y,row):
        g,T,U,lx,hx,ly,hy=row
        if not (lx<=x<=hx and ly<=y<=hy):return False
        if not g:return x==y==0
        if x%g or y%g:return False
        h=y//g-T*(x//g)
        return h%U==0 if U else h==0
    def openroot(a):
        if not allowed(*target,H[a]):return False
        cur={target}
        for i in range(a,m+1):
            v,w,d=V[i]; nxt=set()
            for x,y in cur:
                for s in range(int(i==a),d+1):
                    xx,yy=x-s*v,y-s*w
                    if xx==yy==0:return True
                    if allowed(xx,yy,H[i+1]):
                        nxt.add((xx,yy))
                        if len(nxt)>cap:return True
            if not nxt:return False
            cur=nxt
        raise AssertionError
    return {a for a in range(1,m+1) if openroot(a)}

def query(exe,n,u,rs,js,msec,limit):
    e=(n&1)^u; a=min(rs)
    mask=sum(1<<(r-a) for r in rs)
    assert max(rs)<js[0][1] and max(rs)-a<40
    args=[len(js),mask,msec,limit]
    last=a
    for g,(p,b) in enumerate(js):
        t=n-p
        assert t==b-1 and p>n//2 and p*p<2**31
        target=[sum((-1)**j*comb(t,j)*(n-2*j)**h for j in range(t+1))%p
                if u and t<=h else 0 for h in (e,e+2)]
        w=b-last
        h=min(14,(w+1)//2 if not g else w)
        if g and 14<w<18:h=13
        assert w-h<=20
        args.extend([p,b-a,h,*target])
        c=(-1)**(t&1); cols=[]
        for j in range(t,a-1,-1):
            z=(n-2*j)%p
            x=c*(z if e else 1)%p
            cols.append((x,x*z*z%p))
            c=-c*j*pow(t-j+1,-1,p)%p
        for v in reversed(cols):args.extend(v)
        last=b
    result=subprocess.run([exe],input=" ".join(map(str,args)),text=True,
                          capture_output=True,check=True,timeout=msec/1000+12)
    cut,live,work=map(int,result.stdout.split())
    return bool(cut),{r for r in rs if live>>(r-a)&1},work

def jumps(n):
    return [(p,n-p+1) for p in reversed(list(map(int,primerange(n//2+1,n+1))))]

def sweep(exe,n,u,pending,fw,gap,ms,depth,deadline):
    js=jumps(n); groups=defaultdict(list); q=0
    for r in sorted(pending):
        while q<len(js) and js[q][1]<=r:q+=1
        if q<len(js) and js[q][1]-r<=fw:groups[q].append(r)
    counts=Counter()
    for q,rs in sorted(groups.items(),key=lambda z:js[z[0]][1]-min(z[1])):
        if monotonic()>deadline-2:break
        end=q+1
        while end<len(js) and js[end][1]-js[end-1][1]<=gap and js[end][1]-min(rs)<=depth:
            end+=1
        cut,live,work=query(exe,n,u,rs,js[q:end],max(1,min(ms,int(1000*(deadline-monotonic()-1)))),
                            1500000000)
        counts["cut_jobs"]+=cut
        counts["groups"]+=1
        counts["probes"]+=work
        if not cut:
            dead=set(rs)-live; pending-=dead
            counts["dead"]+=len(dead)
    return dict(counts)

with TemporaryDirectory() as work:
    code=Path(work)/"pr.cc";exe=str(Path(work)/"pr")
    code.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(code),"-o",exe],check=True)
    pos=neg=jobs=0
    for n in (19,24,31,42,51,62):
        for u in (0,1):
            e=(n&1)^u
            for q,(p,b0) in enumerate(jumps(n)):
                a=max(1,b0-4)
                if a>=b0:continue
                rs=list(range(a,b0))
                js=[(p,b) for p,b in jumps(n)[q:] if b-a<=8]
                b=js[-1][1]
                truth=set()
                for s in product((0,1,2),repeat=b-a):
                    r=next((a+i for i,v in enumerate(s) if v),None)
                    if r not in rs or r in truth:continue
                    if all((sum(v*(-1)**j*comb(n,j)*(n-2*j)**h for j,v in enumerate(s,a))
                            -(sum((-1)**j*comb(n,j)*(n-2*j)**h for j in
                                  range(((n-1)//2 if u else n//2)+1)) if u else 0))%p==0
                           for h in (e,e+2) for p,_ in js):
                        truth.add(r)
                cut,live,_=query(exe,n,u,rs,js,3000,500000)
                assert not cut and live==truth,(n,u,a,live,truth)
                pos+=len(live);neg+=len(rs)-len(live);jobs+=1
    print("both_parities_both_endpoint_types_block_oracles",jobs,"positive",pos,"negative",neg,flush=True)

    deadline=monotonic()+234
    open_sets={}
    for n in (8193,8194,8195,8196):
        for u in (0,1):
            if monotonic()>deadline-5:break
            pending=exact_suffix(n,u,8); open_sets[n,u]=pending
            before=len(pending)
            for fw,gap,ms,depth in ((22,12,300,75),(28,20,1100,95)):
                if not pending or monotonic()>deadline-3:break
                st=sweep(exe,n,u,pending,fw,gap,ms,depth,deadline)
                print("n",n,"unequal",u,"first_window",fw,"initial_suffix_cutoffs_or_matches",before,
                      "stats",st,"remaining",len(pending),flush=True)
            if len(pending)<=80:print("open",n,u,sorted(pending),flush=True)
    for n in (8193,8194,8195,8196):
        for u in (0,1):
            pending=open_sets.get((n,u))
            if not pending or monotonic()>deadline-4:continue
            st=sweep(exe,n,u,pending,34,23,75000,105,deadline)
            print("wide_join",n,u,st,"remaining",len(pending),sorted(pending) if len(pending)<=80 else "",
                  flush=True)
    print("whole_size_status",{n:("EXHAUSTED" if all((n,u) in open_sets and not open_sets[n,u]
                                                    for u in (0,1)) else "NOT_EXHAUSTED")
                               for n in (8193,8194,8195,8196)},flush=True)
```
