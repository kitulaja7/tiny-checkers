import json,os
from urllib.request import*
E=os.environ["MAKEFUN_ENV_URL"]
D=(1,1,-1,-1);G=(-1,1,-1,1)
def rc(s):
 r=s>>2;return r,(s&3)*2+(r&1)
JM=[];SM=[]
for s in range(32):
 r,f=rc(s);a=[[],[],[]];b=[[],[],[]]
 for d in range(4):
  r1,f1=r+D[d],f+G[d]
  if 0<=r1<8 and 0<=f1<8:
   m=r1*4+(f1>>1);b[2].append(m);b[d>1].append(m)
   r2,f2=r1+D[d],f1+G[d]
   if 0<=r2<8 and 0<=f2<8:
    p=(m,r2*4+(f2>>1));a[2].append(p);a[d>1].append(p)
 JM.append(tuple(map(tuple,a)));SM.append(tuple(map(tuple,b)))
MP=(-1,8,4,8,2,2,2,1,3,7,7,4,7,10,10,6,10,14,14,11,16,19,19,15,21,22,22,22,0,0,0,-1)
KP=(-6,0,3,-3,0,6,3,-3,0,6,9,3,6,12,9,3,3,9,12,6,3,9,6,0,-3,3,6,0,-3,3,0,-6)
M=10**5
def dfs(c,o,t,a,p,w,k,s,v):
 f=0
 for m,l in JM[c][w]:
  if t>>m&1 and not o>>l&1:
   f=1;n=a|(1<<m);q=p+(l,);z=not k and(l>27 if s==0 else l<4)
   if z:v.append((q,n,1,k))
   else:dfs(l,o&~(1<<m),t&~(1<<m),n,q,w,k,s,v)
 if not f and a:v.append((p,a,0,k))
def gn(B,W,K,s):
 u=B if s==0 else W;t=W if s==0 else B;o=B|W;v=[];z=[]
 m=u
 while m:
  q=m&-m;p=q.bit_length()-1;m^=q;k=(K>>p)&1;w=2 if k else s
  dfs(p,o,t,0,(p,),w,k,s,v)
  for t2 in SM[p][w]:
   if not o>>t2&1:
    c=not k and(t2>27 if s==0 else t2<4);z.append(((p,t2),0,c,bool(k)))
 return(v,1)if v else(z,0)
def ev(B,W,K,s,n=0):
 a=b=0
 for X,g in((B,1),(W,-1)):
  m=X
  while m:
   q=m&-m;p=q.bit_length()-1;m^=q;k=(K>>p)&1;a+=g*(100,130)[k];b+=g*(MP,KP)[k][p if g>0 else 31-p]
 c=(B|W).bit_count();a+=a*(24-c)//48+b
 return a if s==0 else -a
def mm(B,W,K,s,v):
 p,a,c,k=v;f=p[0];t=p[-1]
 if s==0:B=(B^(1<<f))|(1<<t);W&=~a
 else:W=(W^(1<<f))|(1<<t);B&=~a
 K&=~a
 K^=(1<<f)|(1<<t)if k else 1<<t if c else 0
 return B,W,K
N=0;A=0;T={};KL=[[0,0]for _ in range(128)];H=[0]*2048
def sr(B,W,K,s,d,a,b,y,q):
 global N,A
 N+=1
 if N>=L:A=1;return 0
 if q>=40:return 0
 v,c=gn(B,W,K,s)
 if not v:return -M+y
 if d<=0 and not c:return ev(B,W,K,s,len(v))
 if d<0:d=0
 z=(B,W,K,s,q);t=T.get(z);m=None
 if t is not None:
  e,f,o,w=t
  if e>=d:
   o2=o
   if o2>M-1000:o2-=y
   elif o2<-M+1000:o2+=y
   if f==0 or(f==1 and o2>=b)or(f==2 and o2<=a):return o2
  m=w
 v=od(v,m,s,y)
 a0=a;be=-M-1;bm=v[0]
 for i,w in enumerate(v):
  B2,W2,K2=mm(B,W,K,s,w);q2=0 if w[1] else q+1
  if i>2 and d>2 and not w[1] and not w[2]:
   o=-sr(B2,W2,K2,s^1,d-2,-a-1,-a,y+1,q2)
   if not A and o>a:o=-sr(B2,W2,K2,s^1,d-1,-b,-a,y+1,q2)
  else:o=-sr(B2,W2,K2,s^1,d-1,-b,-a,y+1,q2)
  if A:return 0
  if o>be:be=o;bm=w
  if o>a:a=o
  if a>=b:
   if not w[1] and not w[2]:
    k=KL[y]
    if k[0]!=w:k[1]=k[0];k[0]=w
    H[s<<10|w[0][0]<<5|w[0][-1]]+=d*d+1
   break
 f=0
 if be<=a0:f=2
 elif be>=b:f=1
 o=be
 if o>M-1000:o+=y
 elif o<-M+1000:o-=y
 if z not in T or T[z][0]<=d:T[z]=(d,f,o,bm)
 return be
def od(v,t,s,y):
 k=KL[y];h=s<<10
 def f(w):
  if w==t:return 1000000
  if w[1]:return 500000+w[1].bit_count()*1000+(100 if w[2] else 0)
  if w[2]:return 400000
  if w in k:return 300000+(w==k[0])
  return H[h|w[0][0]<<5|w[0][-1]]
 return sorted(v,key=f,reverse=True)
def rt(B,W,K,s,q):
 global N,A
 N=0;A=0
 v,c=gn(B,W,K,s)
 if len(v)==1:return v[0]
 o=od(v,None,s,0);be=o[0]
 for d in range(1,65):
  a=-M;z=[]
  for w in o:
   B2,W2,K2=mm(B,W,K,s,w);q2=0 if w[1] else q+1
   x=-sr(B2,W2,K2,s^1,d-1,-M,-a,1,q2)
   if A:break
   z.append((x,w))
   if x>a:a=x
  if A:break
  z.sort(key=lambda t:t[0],reverse=True);o=[w for _,w in z];be=o[0]
  if z[0][0]>=M-200:break
 return be
def ps(p):
 a=p.split();B=W=K=0
 for i,ch in enumerate(a[0]):
  if ch!='.':
   b=1<<i
   if ch in'bB':B|=b
   else:W|=b
   if ch.isupper():K|=b
 return B,W,K,0 if a[1]=='b' else 1,int(a[2])
NM=["abcdefgh"[rc(s)[1]]+str(rc(s)[0]+1)for s in range(32)]
def post(p,b):
 q=Request(E+p,data=json.dumps(b).encode())
 try:
  with urlopen(q)as r:return json.load(r)
 except Exception:raise
TOT=0
while 1:
 g=post("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  B,W,K,s,q=ps(g["position"])
  L=(25000,15000,8000)[(TOT>6e6)+(TOT>1e7)]
  v=rt(B,W,K,s,q)
  TOT+=N
  ms="".join(NM[x]for x in v[0])
  if ms not in(lm:=g["legal_moves"]):ms=lm[0]
  g=post("/move",{"game":g["game"],"move":ms})
