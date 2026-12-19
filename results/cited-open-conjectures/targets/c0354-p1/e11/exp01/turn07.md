```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess
import numpy as np

start = monotonic()
J = range(16)
pm = [(1 << j)-1 for j in J]
pc = np.array([s.bit_count() for s in range(32768)], dtype=np.int8)
ab = [(a,b) for a in range(7) for b in range(7-a)]
H = [32768,12952,6946,2942,940,212,30,12952,5119,2030,680,169,27,
     6946,2030,584,134,23,2942,680,134,20,940,169,23,212,27,30]

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
def splits(p,q):
    return [2*L(p+2*r,r)*L(q+14-2*r,7-r) for r in range(8)]
def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        v=x&-x
        yield v.bit_length()-1
        x^=v
def planted(u,r):
    a,s,b=u
    return (s&pm[2*r]).bit_count()>=a+r and (s>>(2*r+1)).bit_count()+b<=7-r

# Independently check the narrow gap between the old conditional cutoff
# and the cutoff obtained using only the unconditional Turn 4 bounds.
co = [sum(h*factorial(7-a)//factorial(b) for (a,b),h in zip(ab,H) if 7-a-b==j)
      for j in range(1,8)]
def R(x):
    return sum(Fraction(c,x**j) for j,c in enumerate(co,1))
x=1
while R(x)>1:
    x+=1
bridge=0
worst=None
for q in range(729,x+6):
    qb=[sum(h*C(q,b) for (t,b),h in zip(ab,H) if t==a) for a in range(7)]
    for p in range(2,q+1):
        u=sum(C(p,a)*qb[a] for a in range(7))
        B=max(splits(p,q))
        if worst is None or u*worst[1]>worst[0]*B:
            worst=(u,B,p,q)
        assert 2*u<=B
        bridge+=1
print("INDEPENDENT LARGE-q: coeffs",co,"R(x-1),R(x)",x,R(x-1),R(x),
      "R cut q",x+6,"bridge pairs",bridge,"largest lower-layer U/B in bridge",worst,
      flush=True)

V=[]
for s in range(32768):
    h=max(2*(s&m).bit_count()-j for j,m in enumerate(pm))
    for a,b in ab:
        if h>=max(2*a,2*(s.bit_count()+b)-15):
            V.append((a,s,b))

class Graph:
    def __init__(self,U):
        a,s,b=np.asarray(U,dtype=np.int32).T
        k=pc[s]
        f=[]; g=[]
        for j,m in enumerate(pm):
            c=pc[s&m]
            f.append([pack(c-a>=h) for h in range(23)])
            g.append([pack(15-j-k+c-b>=h) for h in range(23)])
        self.data=[]
        for a,s,b in U:
            z=[(j,(s&pm[j]).bit_count()) for j in J
               if j in (0,15) or ((s>>(j-1))&3)==1]
            self.data.append(([f[j][j-c+a] for j,c in z],
                              [g[j][s.bit_count()-c+b] for j,c in z]))
    def row(self,i):
        us,vs=self.data[i]; x=y=0
        for z in us: x|=z
        for z in vs: y|=z
        return x&y

G=Graph(V)
aa,ss,bb=np.asarray(V,dtype=np.int32).T
masks=[pack((aa==a)&(bb==b)) for a,b in ab]
ranks=[pack(pc[ss]==k) for k in J]
def rk(k,t):
    if t<=0: return C(15,k)
    if t>k: return 0
    return max(sum(C(t+2*r,i)*C(15-t-2*r,k-i) for i in range(t+r,min(k,t+2*r)+1))
               for r in range((15-t)//2+1))
rc=[[rk(k,max(2*a,2*k-15+2*b)) for k in J] for a,b in ab]
def caps(D):
    out=[]
    for i,m in enumerate(masks):
        E=D&m; n=E.bit_count()
        if n>H[i]//2:
            n=sum(min(c,(E&k).bit_count()) for c,k in zip(rc[i],ranks) if c)
        out.append(min(n,H[i]))
    return out

pairs=[]; W=[]; bs=[]
for q in range(2,154):
    for p in range(2,min(q,107)+1):
        w=[C(p,a)*C(q,b) for a,b in ab]; B=max(splits(p,q))
        if sum(x*h for x,h in zip(w,H))>B:
            pairs.append((p,q)); W.append(w); bs.append(B)
W=np.array(W,dtype=np.int64); bs=np.array(bs,dtype=np.int64)
bad=np.zeros(len(bs),bool)
D=(1<<len(V))-1
for t in (6,5):
    seq=sorted(np.flatnonzero(aa+bb==t).tolist(),key=lambda i:((D&G.row(i)).bit_count(),i))
    for i in seq:
        v=caps(D&G.row(i))
        bad |= (W[:,ab.index((V[i][0],V[i][2]))]>0)&(W@v>bs)
        D^=1<<i
bad |= W@caps(D)>bs
P=[z for z,f in zip(pairs,bad) if f]
assert len(P)==746

bucket={}; reps=[]; counts=[]; memberships=[]
for i,u in enumerate(V):
    n=G.row(i)
    assert (n>>i)&1
    key=hash(n)
    for g in bucket.get(key,()):
        if G.row(reps[g])==n: break
    else:
        g=len(reps); reps.append(i); bucket.setdefault(key,[]).append(g)
        counts.append([0]*28); memberships.append(0)
    counts[g][ab.index((u[0],u[2]))]+=1
    memberships[g]|=sum(1<<r for r in range(8) if planted(u,r))
U=[V[i] for i in reps]
counts=np.array(counts,dtype=np.int32)
del G,bucket
G=Graph(U)
N=len(U); full=(1<<N)-1
print("UNIVERSAL",len(V),N,"residual pairs",len(P),"seconds",round(monotonic()-start,1),flush=True)

native=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using Q=uint64_t;
struct Prefix {Q count[2]={},missing[2]={}; int a,bk,id;};
struct Solver{
 int n,k,cut;
 std::vector<int> ofs{0};
 std::vector<uint16_t> lo,hi;
 std::vector<Q> val;
 std::vector<Prefix> pfx;
 Solver(int n,int c):n(n),k((n+63)/64),cut(c){}
 void add(const Q*x,int a,int s,int b,int id){
   for(int j=0;j<k;){
     Q v=x[j];int l=j++;
     while(j<k && x[j]==v)++j;
     if(v){lo.push_back(l);hi.push_back(j);val.push_back(v);}
   }
   ofs.push_back(val.size());
   Prefix p;p.a=a;p.bk=b+__builtin_popcount((unsigned)s);p.id=id;
   for(int j=0;j<16;j++){
     int c=__builtin_popcount((unsigned)s&((1u<<j)-1));
     p.count[j>>3]|=Q(c)<<(8*(j&7));
     p.missing[j>>3]|=Q(j-c)<<(8*(j&7));
   }
   pfx.push_back(p);
 }
 // Independent direct prefix test, eight unsigned byte lanes per word.
 bool compatible(int i,int j)const{
   const auto &s=pfx[i],&t=pfx[j];
   Q h=std::max(s.a+t.a,s.bk+t.bk-15)*0x0101010101010101ULL;
   constexpr Q high=0x8080808080808080ULL;
   for(int z=0;z<2;z++)
     if(((high+t.count[z]-s.missing[z]-h)&high)!=0)return true;
   return false;
 }
 void filter(int i,std::vector<int>&pos,Q*x)const{
   int w=0,t=ofs[i],end=ofs[i+1];
   for(int z:pos){
     while(t<end && hi[t]<=z)++t;
     if(t==end)break;
     if(lo[t]<=z && (x[z]&=val[t]))pos[w++]=z;
   }
   pos.resize(w);
 }
 Q run(const Q*W,Q*stats,const char*dump)const{
   FILE*out=dump?fopen(dump,"wb"):nullptr;
   if(dump)assert(out);
   std::vector<Q>w(W,W+n),A(k),x(k);
   std::vector<int>C,pos;
   for(int i=0;i<n;i++)if(w[i])A[i>>6]|=Q(1)<<(i&63);
   Q ub=0,nb=0,checks=0,hash=1469598103934665603ULL;
   auto token=[&](Q z){hash=(hash^z)*1099511628211ULL;};
   auto record=[&](Q m){
     token(m);token(C.size());
     if(out)fprintf(out,"%llu",(unsigned long long)m);
     for(unsigned u=0;u<C.size();u++){
       int i=C[u];token(pfx[i].id);
       if(out)fprintf(out," %d",pfx[i].id);
       for(unsigned v=0;v<u;v++){assert(!compatible(i,C[v]));++checks;}
     }
     if(out)fputc('\n',out);
     ub+=m;++nb;
   };
   int l=0;
   while(l<cut){
     while(l<cut && !w[l])++l;
     if(l==cut)break;
     C.clear();C.push_back(l);
     int a=-1;
     for(int t=ofs[l];t<ofs[l+1] && a<0;t++){
       for(int z=std::max(cut>>6,(int)lo[t]);z<hi[t];z++){
         Q v=A[z]&val[t];if(z==cut>>6)v&=~Q(0)<<(cut&63);
         if(v){a=z*64+__builtin_ctzll(v);break;}
       }
     }
     if(a>=0)C.push_back(a);
     int seed=a<0?l:a,last=(cut+63)/64;pos.clear();
     for(int t=ofs[seed];t<ofs[seed+1];t++)
       for(int z=std::max(l>>6,(int)lo[t]);z<std::min(last,(int)hi[t]);z++){
         Q v=val[t]&A[z];
         if(z==last-1 && (cut&63))v&=(Q(1)<<(cut&63))-1;
         if(v){x[z]=v;pos.push_back(z);}
       }
     if(a>=0)filter(l,pos,x.data());
     while(!pos.empty()){
       int j=pos[0]*64+__builtin_ctzll(x[pos[0]]);
       C.push_back(j);filter(j,pos,x.data());
     }
     Q m=w[l];for(int i:C)m=std::min(m,w[i]);
     assert(m);record(m);
     for(int i:C)if(!(w[i]-=m))A[i>>6]^=Q(1)<<(i&63);
   }
   for(int i=cut;i<n;i++)if(w[i]){
     C.assign(1,i);record(w[i]);w[i]=0;
   }
   for(Q v:w)assert(!v);
   if(out)assert(fclose(out)==0);
   stats[0]=nb;stats[1]=checks;stats[2]=hash;return ub;
 }
};
extern "C"{
void* mk(int n,int c){return new Solver(n,c);}
void add(void*g,const Q*x,int a,int s,int b,int i){((Solver*)g)->add(x,a,s,b,i);}
Q run(void*g,const Q*w,Q*t,const char*d){return ((Solver*)g)->run(w,t,d);}
void release(void*g){delete (Solver*)g;}
}
'''
res=[]
with TemporaryDirectory() as tmp:
    cpp=Path(tmp)/"bins.cpp"; so=Path(tmp)/"bins.so"; cpp.write_text(native)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(cpp),"-o",str(so)],check=True)
    lib=ct.CDLL(str(so)); ptr=ct.c_void_p; integer=ct.c_int
    for name,args,ret in [("mk",[integer,integer],ptr),("add",[ptr,ptr]+[integer]*4,None),
                          ("run",[ptr,ptr,ptr,ct.c_char_p],ct.c_uint64),("release",[ptr],None)]:
        f=getattr(lib,name); f.argtypes=args; f.restype=ret
    for r in (3,2,1,0):
        group=sorted((p,q) for p,q in P if (sp:=splits(p,q)).index(max(sp))==r)
        A=pack([(m>>r)&1 for m in memberships]); O=full^A
        ax=set(bits(A))
        def key(i):
            ina=i in ax
            h=(O if ina else A)&~G.row(i)
            return ina,h.bit_count(),-memberships[i].bit_count(),U[i],i
        order=sorted(range(N),key=key)
        ix=np.array(order,dtype=np.int32)
        T=[U[i] for i in order]; local=Graph(T); cut=N-len(ax)
        handle=lib.mk(N,cut); width=((N+63)//64)*8
        for i,(a,s,b) in enumerate(T):
            z=full^local.row(i)
            assert not (z>>i)&1
            if i>=cut: assert not z>>cut
            lib.add(handle,z.to_bytes(width,"little"),a,s,b,order[i])
        del local
        rows=[]
        for p,q in group:
            w=np.ascontiguousarray((counts@np.array([C(p,a)*C(q,b) for a,b in ab],
                                                     dtype=np.int64))[ix],dtype=np.uint64)
            assert sum(map(int,w))<2**63
            stats=np.zeros(3,dtype=np.uint64)
            # Replace None by b"bins.txt" to emit every (multiplicity, quotient IDs) row.
            ub=lib.run(handle,w.ctypes.data,stats.ctypes.data,None)
            B=max(splits(p,q))
            assert ub>=sum(map(int,w[cut:]))
            rows.append((p,q,r,ub,B,*map(int,stats)))
        lib.release(handle)
        res.extend(rows)
        print("GROUP",r,"solved",sum(v<=b for p,q,r,v,b,*_ in rows),"/",len(rows),
              "unresolved (p,q,excess)",[(p,q,v-b) for p,q,r,v,b,*_ in rows if v>b],
              "elapsed",round(monotonic()-start,1),flush=True)

assert len(res)==746
stream="".join(",".join(map(str,z))+"\n" for z in sorted(res))
print("AUDITED",len(res),"certified",sum(z[3]<=z[4] for z in res),
      "bins",sum(z[5] for z in res),"direct within-bin prefix checks",sum(z[6] for z in res),
      "sorted (p,q,r,ub,B,bins,checks,hash) SHA256",sha256(stream.encode()).hexdigest(),
      "elapsed",round(monotonic()-start,1),flush=True)
```
