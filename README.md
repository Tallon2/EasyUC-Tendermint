# EasyUC Tendermint

This artifact mechanizes a weighted, multi-round Tendermint model under
static Byzantine voting weight below one third. It checks agreement
across rounds and proves equality of the environment's finite-budget
output distributions in the real and ideal port executions. It also
checks the relay simulator's cost bound and a conditional post-GST
termination bound under the stated round-service assumptions.

## Reproduce

Build [EasyCrypt](https://github.com/EasyCrypt/easycrypt/tree/761aaf25)
and the [EasyUC interpreter](https://github.com/easyuc/EasyUC/tree/97be5322/uc-dsl)
at the revisions used for the recorded run. From this repository:

```bash
EASYUC_DSL_DIR=/absolute/path/to/EasyUC/uc-dsl ./verify.sh
```

The script looks for `easycrypt` on `PATH` and for `ucdsl` in the
specified EasyUC directory's `bin` subdirectory or on `PATH`. Use
`EASYCRYPT` or `UCDSL` to override those executable paths. The checks
run without an external SMT solver.

[verification.log](verification.log) records the current regression run.
[verification.png](verification.png) shows the original same-round
example.

## 第一阶段 · 固定高度单轮

本阶段在原有加权 quorum 和同轮一致性证明上，机械化验证**固定高度、单轮模型的真实世界与理想世界可见记录相等**。验证者数量、正整数权重和静态腐败集合是参数，要求腐败总权重严格小于总权重的三分之一。

## 模型与证明

| 文件 | 内容 |
| --- | --- |
| [WeightedQuorum.ec](WeightedQuorum.ec) | 原有加权 quorum 交集、诚实交集和证书唯一性。 |
| [SingleRound.ec](SingleRound.ec) | 原有认证投递、消息去重、决定证书和同轮一致性。 |
| [RoundSimulation.ec](RoundSimulation.ec) | 定义真实世界转移、理想功能转移、模拟器转发和观察实验。 |
| [TendermintSimulation.uc](TendermintSimulation.uc) | 将两套转移接入 EasyUC，定义客户端、调度器、理想控制接口和模拟器。 |
| [simulation-demo.uci](simulation-demo.uci) | 在两个世界分别运行同一条四节点轨迹，断言通知及直接决定输出。 |
| [TendermintRound.uc](TendermintRound.uc) · [demo.uci](demo.uci) | 原同轮一致性模型与演示，仍由验证脚本执行。 |

诚实提议者的客户端在初始化时直接提交一个候选值。调度器收到的回执只携带提议者标识。激活命令选择节点和操作阶段，由本地规则根据候选或已送达证据决定区块。腐败方注入只能使用其自身的静态身份。投递按公开句柄 `(origin, phase, block)` 引用已经发布的认证记录。真实侧维护独立的信道登记表，理想侧从功能历史查找记录，并在决定时额外检查已输出值的一致性。模拟器只转发调度命令和公开通知，决定由理想功能直接发给客户端。

证明依次建立三个结论。

1. `channel_matches` 证明真实侧登记表是协议历史的发布投影时，两边接受同一批投递。
2. `guard_unreachable` 复用加权同轮一致性，证明理想侧的额外守卫永远不会挡住真实侧的合法决定。`round_step_equivalence` 据此证明同一输入下两边输出相等，后继状态保持对应。
3. `round_experiment_equivalence` 对任意非负交互步数及任意根据完整可见记录选择下一步操作、或选择停止的策略，证明两边记录相等。固定环境和攻击者随机带后，策略可视为确定的。两边用同分布随机带时，这个逐随机带结果推出本模型中的视图同分布，其分布等式由 `round_view_distribution` 检查，并推出基于该视图计算的区别位同分布。

## 给导师演示

新演示的权重为 `(5,1,1,2)`，节点 3 腐败。两边都先返回不含候选值的回执，随后拒绝投递未发布的提案和冒用诚实身份的注入。提议者激活后公开区块 `42`。节点 0 重复接收同一条权重为 5 的 precommit 后仍无法决定，收到腐败方以其自身身份发布的匹配投票后，权重达到 7 并决定 `42`。

阶段定理比较的是单会话、单候选输入、仅区块投票的抽象交互实验。它共享原模型的投票和决定规则，客户端端口和消息路由由 EasyUC 演示检查。论文完整的 `GEXEC` 定理还需要纳入跨轮锁、`nil`、超时、共享时钟和外部会话交错，并建立抽象执行器与论文 GUC 语义之间的对应。


## 第二阶段 · 固定高度多轮

第二阶段沿用加权 quorum，在同一个高度内建模任意轮次和合法事件序列。诚实节点的本地历史包含已经进入的轮次、投票、已接收的认证记录和有效值证据。非 nil 的 precommit 表示本地块锁。换轮与 nil 不会清除历史块锁。允许根据认证的高轮消息跳轮，并保留旧轮提案和证书以供迟到投递及决定。

| 文件 | 用途 |
| --- | --- |
| [MultiRound.ec](MultiRound.ec) | 定义多轮转移，证明锁守卫、认证证据与任意轮次间的决定一致性。 |
| [MultiRoundSimulation.ec](MultiRoundSimulation.ec) | 建立信道登记表与理想功能历史的对应，证明额外决定守卫不会阻断合法决定，以及多轮交互的视图同分布。 |
| [TendermintMultiRound.uc](TendermintMultiRound.uc) | 易执行的真实侧、理想功能和模拟器接口，客户端决定附带证书来源轮。 |
| [MultiRoundDemo.ec](MultiRoundDemo.ec) | 通过计算检查两边各 38 条命令的预期响应，覆盖第 0、1、2 轮。 |
| [MultiRoundRoute.ec](MultiRoundRoute.ec) · [multi-round-demo.uci](multi-round-demo.uci) | 供解释器选用的具体轨迹等式与双世界脚本。等式由 EasyCrypt 从通用转移计算证明，用有名字的历史前缀压缩解释器状态。 |

证明入口是 `lock_requires_earlier_quorum`。如果诚实节点先对 `v` 发出块 precommit，后在更高轮对不同块 `w` 发出 prevote，那么必有一轮介于这两票之间（可等于原锁轮，严格小于新投票轮）已经形成 `w` 的 prevote quorum。`commit_blocks_conflicting_prevotes` 对冲突轮做强归纳。加权 quorum 的诚实交集迫使假设成立的冲突证书在更早一轮出现，归纳排除它。`cross_round_agreement` 用这条结论比较任意两份决定证书，`multi_view_distribution` 再将其用于理想侧决定守卫和两世界观察分布。

演示中，节点 0 在第 0 轮锁定 `42`，进入第 1 轮后拒绝 `99`，也拒绝给 `99` 空报旧轮 PoLC 的提案。另一节点在接收到高轮消息后跳轮，收到真实的迟到 prevote quorum 后才能按旧轮 PoLC 为 `42` 投票。节点 0 经 nil precommit 后进入第 2 轮，仍能用第 0 轮证书决定 `42`，重复决定被拒绝。使用上面的 `verify.sh` 可同时复验两个阶段。

验证范围为固定高度的安全与抽象交互等价。轮次推进和 nil 使用抽象调度触发，保留证书或高轮参与门槛，省去具体定时器生命周期。状态机以历史表示本地状态，采用配置顺序循环选提议者、一个共享的固定候选值和非负整数块值。诊断接口还显式报告换轮和识别 PoLC。共享参考时钟、精确调度和不同会话交错留待与论文完整 GUC 执行语义对接。

## 第三阶段 · 共享参考时钟和会话交错

每个世界有一个初始为零的参考时钟。环境的 `Tick` 将它加一，环境与调度器都可以读取。每个会话单独维护其配置、共识历史、认证信道与定时器。同一时钟参与每个会话的到期检查，开启新会话只初始化新会话的状态。会话 ID 由路由层与消息引用绑定，随后仍要在目标会话的认证记录中核对原始包。

| 文件 | 用途 |
| --- | --- |
| [SharedClock.ec](SharedClock.ec) | 时钟权限、定时器状态、会话路由、逐步耦合、可见记录同分布和环境输出位同分布。 |
| [TendermintSharedClock.uc](TendermintSharedClock.uc) | 环境直连接口及调度器接口。理想侧模拟器转发调度命令与通知，环境直连时钟请求和决定走客户端端口。 |
| [SharedClockDemo.ec](SharedClockDemo.ec) | 计算检查同一条由 54 个命令组成的双会话轨迹。 |
| [SharedClockRoute.ec](SharedClockRoute.ec) · [shared-clock-demo.uci](shared-clock-demo.uci) | 解释器使用的逐步计算等式与双世界脚本。各等式以对应世界的实际转移计算得到。 |

定时器键为会话内的 `(owner,round,phase)`，实例带单调递增的会话局部 generation。调度器只可请求启动满足协议门槛的定时器，持续时间由模型给出。未到期的轮询返回 remaining，旧 tag 或旧 generation 不触发转移。到期且匹配时，`Wake` 将提案、prevote 或 precommit 阶段的超时分别转译为 nil prevote、nil precommit 或普通换轮。有 nil 证书的立即 precommit 和满足高轮参与门槛的跳轮仍可直接运行。正常投票或换轮会清理已经失效的定时器。仅推进共享时钟时，等待中的节点仍需要调度激活。

`shared_step_pair` 维持一个对应关系：参考时间相同，每个会话配对的历史和定时器相同，真实侧独立登记表是对应理想历史的发布投影。它分别处理环境创建会话、读时与推进时钟，以及调度器读时和选定会话执行。局部动作调用第二阶段的 `multi_step_equivalence`，因此理想侧依旧不会用额外的决定守卫阻断真实侧的合法决定。再对任意有限步数归纳，可见记录相同，最终得到 `abstract_gexec_true_probability` 中两世界环境输出 1 的概率相等。

### 与论文 GUC 定理的对应

| 论文部分 | 第三阶段中的实现 |
| --- | --- |
| 共享 \(\mathcal G_{\mathsf{refClock}}\) | 每个世界的时钟由环境端口推进，所有会话读取同一时间。 |
| 会话内信道与计时资源 | 会话地图按 `sid` 路由，认证队列与相对计时状态由会话持有。 |
| \(\mathcal S\) 的转发 | 模拟器转发会话调度命令和相应观察。环境的直连动作绕过模拟器。 |
| \(\mathsf{GEXEC}\) 输出位 | 带随机带的自适应策略驱动有限交互，并由环境从整份记录和私有输入计算输出位。 |

程序检查的是上述有限交互语义中的输出分布等式。每个会话固定一个高度与候选配置，定时器时长采用 `round + phase + 1`，保留阶段二的公开诊断通知和消息句柄抽象。EasyUC 驱动还显式执行控制权交接并验证路由。论文一般 ITM/GUC 语义、具体消息 ID 与收件人绑定、任意外部协议的行为对应以及 PPT 开销仍需另行建立。证明允许时钟或调度停止，故终止界仍由论文的定时活性论证承担。

## 第四阶段 · 按消息 ID 投递的认证信道

在第三阶段的共享时钟和会话交错模型上，增加按消息 ID 操作的信道适配层。每个会话创建时确定一个高度。共识核心接受一次发布后，适配层为配置内的每个收件人分配独立投递 ID，ID 为 `(sid, height, sequence)`。记录的收件人和原始包保存在追加式信道表中。随后调度器使用 ID 请求投递，载荷由信道表恢复后才交给共识核心。

| 文件 | 用途 |
| --- | --- |
| [AddressedGExec.ec](AddressedGExec.ec) | 认证投递、转发规则、到共享时钟核心的轨迹投影，以及带地址的环境输出位等式。 |
| [TendermintAddressed.uc](TendermintAddressed.uc) | 环境和调度器端口、真实和理想组件、模拟器转发。 |
| [AddressedDemo.ec](AddressedDemo.ec) | 对真实和理想组件分别计算 37 条公开命令的期望响应。 |
| [AddressedRoute.ec](AddressedRoute.ec) · [addressed-demo.uci](addressed-demo.uci) | 由真实转移计算证明的逐步解释器等式与双世界接口测试。 |

`lookup_delivery_sound` 检查成功投递的会话、高度、序号、收件人与原始记录。追加广播或转发记录时，旧 ID 的含义由 `append_keeps_old` 保持，新 ID 的含义由 `fresh_delivery_resolves` 与 `attached_number` 给出。转发必须引用已经投递到该转发者的记录，新的投递 ID 仍绑定原包。阶段二的发送者去重因此继续约束票数。在语义层面，`addressed_trace_projects` 证明，沿实际执行逐步解析 ID 后，过滤掉纯信道动作并重放核心命令，得到相同的核心终态。

`addressed_step_pair` 使用第三阶段的共享时钟单步等价，并维持两边相同的公开信道表。真实或理想核心都只执行通过信道解析的命令，再由适配层给同一公开发布分配相同 ID。对任意有限交互长度归纳，可得完整观察记录相等，进一步由 `addressed_gexec_probability` 得到环境输出 1 的概率相等。信道表增长方面，`fanout_cost` 给出了每次广播增加的记录数。

双世界示例覆盖拒绝错会话、错高度、错收件人和未签发的 ID。还展示了合法转发保留原始投票者，转发和重投不会造成重复计权。补齐第二个合法发送者的票后，两边都能决定 42。运行统一 `verify.sh` 可复验全部阶段。

本阶段将消息 ID、收件人绑定和转发约束接入论文的认证混合模型。比较仍在有限交互执行模型内。每个会话固定一个高度与候选配置，公开广播逐收件人展开，序号采用确定性分配。公开信道适配层在两边相同，核心真实和理想转移仍各自执行。一般 ITM/GUC 工具语义、任意外部协议与完整接口的对应、PPT 开销及终止界仍需单独论证。

## 第五阶段 · 外部机器与独立激活

此阶段将环境、调度器和外部会话表示成分别拥有私有状态与独立反应函数的机器。执行状态记录当前激活者、它收到的一条消息，以及环境是否已经输出。每步只有一台机器执行，随后按类型把控制权交给正确端口。外部会话可以按 ID 互发消息，也可与环境和调度器通信，并读取共享时钟。参考时钟只允许环境推进。共识决定仍由底层直接交给环境。

| 文件 | 用途 |
| --- | --- |
| [ContextGExec.ec](ContextGExec.ec) | 独立激活、消息和权限路由、调度器的中继模拟构造、上下文输出分布等式和到第四阶段的轨迹投影。 |
| [ContextDemo.ec](ContextDemo.ec) | 计算检查环境、调度器和两个外部机器交错执行的双世界示例。 |

给定任意调度反应函数，`simulate_adv` 用同一个构造保存并运行它，构造与环境、外部程序和随机输入无关。`context_step_pair` 保持两世界当前激活者和输入消息相同、各机器的私有状态对应，并维持阶段四的带地址核心关系。`context_gexec_distribution` 对任意初始化随机带、允许的机器反应和非负激活步数证明环境输出分布相等。`None` 表示预算内还没有输出，与 `Some false` 分开记录。`context_gexec_true_probability` 进一步取事件 `Some true` 的概率。

`context_trace_projects` 沿真实激活序列提取带地址的协议调用。略去纯外部通信后，重放这些调用得到相同的协议终态。`context_wire_count` 证明每次激活最多产生一次这样的调用，给出调用数量的上界。演示的两边各经过 22 次激活和 16 次协议调用。两个外部会话分别读到时间 1，时钟保持为 1。决定直接返回给环境，随后环境输出 `true`。第 21 步还没有环境输出位，故也检查了决定与环境输出的区分。

第五阶段的外部执行器由 EasyCrypt 验证。此前 EasyUC 的带地址端口演示仍纳入统一回归。此阶段的接口覆盖带私有状态的外部机器及其交错，执行顺序由显式控制权交接决定。每个共识会话仍固定一个高度和一个候选配置。对一般 ITM、完整应用输入接口的语义映射、按位操作的 PPT 界以及定时终止界，需要独立论证。

## 第六阶段 · 运行时提交私有候选

新增 `OpenApplication sid h cfg` 和 `SubmitAt sid h owner value`。前者只接收公开的验证者、权重和静态腐化集合。后者允许环境在会话建立后向指定诚实验证者提交候选。旧演示依然可以从 `OpenHeight` 使用启动时的候选配置。

| 文件 | 用途 |
| --- | --- |
| [MultiRound.ec](MultiRound.ec) | 从私有输入和已接受的提案事件计算每个验证者的队列。区分已认证的有效值和待选应用输入。 |
| [SharedClock.ec](SharedClock.ec) · [AddressedGExec.ec](AddressedGExec.ec) | 校验会话、高度和诚实归属。给每个验证者的输入分配从 0 开始的回执索引，保持时钟、定时器和公开信道表。 |
| [ContextGExec.ec](ContextGExec.ec) | 环境发起提交，成功回执直接交给调度器。理想侧中继只接收回执，继续使用逐步配对证明。 |
| [PrivateCandidates.ec](PrivateCandidates.ec) · [PrivateCandidateDemo.ec](PrivateCandidateDemo.ec) | 队列、回执和输出分布引理，以及两组候选的双世界演示。 |

回执包括会话、高度、验证者编号和该验证者的输入序号。提交阶段不检查候选有效性。提议者优先使用已有的有效值证据，否则按提交顺序选第一个非负候选。新提案一旦发布，相应候选连同之前跳过的无效输入离开队列。用已有证据重新提案时保留待选队列。调度器可请求激活提议者，公开信道只在提案实际发布时记录候选内容。

`receipt_hides_value` 与 `real_receipt_hides_value` 比较同一个提交端口换用不同候选值时的回执。`private_input_gexec` 对可提交候选的任意环境反应、调度器反应、外部会话和联合随机初始化证明有限激活预算下的环境输出分布相等。演示分别以 42 和 99 为私有输入，前 8 次激活后同样只交付回执，公开信道为空。第 9 次激活才看到不同提案中的区块内容，排在后面的 97 保留在队列。

运行 `verify.sh` 可以复现本阶段的 EasyCrypt 检查及以往的 EasyUC 回归。本阶段继续使用固定高度和非负整数区块作为有效性抽象。完整应用身份接口和可配置有效性谓词、论文信道调度与定时器参数、一般 GUC 语义对应和位复杂度仍需对接。回执等式只比较提交时的观察，后续能够发布提案的时机以及公开后的内容可被观察。

## 第七阶段 · 对齐论文的协议与资源接口

`OpenPolicy` 创建固定高度会话。公开配置增加应用有效性谓词 `Valid_h`、按轮次和阶段配置的精确定时器时长，以及提议者选择函数。旧演示继续使用 `legacy_config` 和原有的诊断接口。配置会话拒绝旧式诚实动作和手工计时器调用。

| 论文接口 | 代码与验收点 |
| --- | --- |
| 私有 `Propose(sid,h,v)` | [TendermintAddressed.uc](TendermintAddressed.uc) 的 `submit_candidate` 按实际源端口、会话和高度查询归属。[AddressedPort.ec](AddressedPort.ec) 检查绑定登记方并证明归属来自绑定表。通用客户端端口拒绝裸 `SubmitFrom`。 |
| `Valid_h` 与私有候选队列 | [MultiRound.ec](MultiRound.ec) 在选择候选、诚实投票和决定时使用配置谓词。提交回执仍只公开元数据。非负整数是区块的模型表示，`-1` 给 nil。 |
| `Activate(p)` 与调度唤醒 | [SharedClock.ec](SharedClock.ec) 的 `Pulse p` 根据当前轮次和本地记录，选择一个协议允许的动作。配置会话拒绝直接指定诚实提案、投票、决定或计时器。 |
| 带地址投递与转发 | [AddressedGExec.ec](AddressedGExec.ec) 按会话、高度、收件人和不可变记录 ID 校验。接收只缓存认证消息，后续节点激活才推进共识。 |
| 精确定时和 GST 后传播 | [SharedClock.ec](SharedClock.ec) 记录启动时刻、配置时长和代次。[PaperInterfaces.ec](PaperInterfaces.ec) 从实际执行提取传播事件，只检查有限前缀内已到期的 `max(t,GST)+Δ` 义务。 |

`service_trace_pair` 证明两个世界产生相同的传播事件，`service_admissibility_pair` 给出相同的有限前缀资格判断。`paper_interface_gexec` 将逐步配对应用到增加这些命令后的上下文执行器。任意有限激活预算下环境输出同分布，无需假设调度器满足传播条件。

[PaperInterfaceDemo.ec](PaperInterfaceDemo.ec) 对每个世界检查 26 条命令。公开谓词接受 42 并跳过 41。提案计时器在刻度 0 启动，刻度 2 才允许空投票。另一个节点通过按 ID 投递获得法定权重后决定 42。对同一条发布前缀，补齐三位诚实验证者的投递能通过传播检查，未投递则不通过。[paper-interfaces.uci](paper-interfaces.uci) 检查实际端口登记、拒绝伪报归属、回执路由和提议者激活。

启动端口作为当前端口绑定的登记方，两边使用固定且相同的动作优先级。模型与论文引用的完整 Algorithm 1 和一般 ITM/GUC 语义之间的执行对应属于第八阶段。模拟器的按位成本及 GST 后终止界分别留待后续。

## 第八阶段 · 端口执行语义和两世界证明的对应

| 文件 | 证明或验收点 |
| --- | --- |
| [GUCExecutionBridge.ec](GUCExecutionBridge.ec) | 依据发送端口和绑定表编译应用输入。显式执行请求、服务和回复。证明每三次调度步收束到原执行器的一次激活，内部阶段没有外部观察，任意有限预算的视图和环境输出在两世界相同。 |
| [GUCTransfer.ec](GUCTransfer.ec) | 对任意独立运行时，按外部激活边界给出视图与输出转接定理。每边需要提供初态对应、下一激活边界对应以及观察或输出投影。每个边界间的内部步数可以不同。 |
| [AlgorithmRuleBridge.ec](AlgorithmRuleBridge.ec) | 对照原始 Tendermint Algorithm 1 的有锁 prevote、区块 precommit、决定、跳轮和超时守卫。配置会话的提案超时仅由非提议者启动，历史演示保留原接口。 |
| [GUCBridgeDemo.ec](GUCBridgeDemo.ec) | 两世界各执行 12 次外部激活，对应 36 次调度步。演示未登记来源被拒绝、私有输入回执、外部会话公共读时和提案后环境输出 1。另检查当前模型需要显式投递提议者自己的提案。 |

`compile_environment` 将环境程序和端口绑定表组合成现有执行器接受的反应函数。注册反馈和拒绝在环境本地返回，协议调用通过地址化信道提交，辅助会话读时直接返回该辅助会话。显式调度器的中间状态没有对外端口。每次交互在此归一化为三个槽位，本地动作使用无观察的填充步骤。该计数用于对齐有限步预算，位复杂度需另证。

`routed_gexec_distribution` 在显式端口执行模型中证明真实与理想输出分布等式。`transfer_gexec_to_external_runtime` 给出接入独立运行时的充分条件。`cut_refinement_preserves_view` 对满足边界观察对应的视图做同样提升。一般 GUC/ITM 解释器还没有给出相应的实例，也仍需说明它的内部步骤何时对外不可见。

本阶段对照原算法的关键守卫，完整的算法轨迹对应仍涉及原算法同一规则内的本地日志、轮次切换时机与本模型的分步交互。固定高度模型也把决定后的下一高度初始化交给协议外层。演示专门固定了显式自投递的差异。下一阶段的 PPT 证明和 GST 后终止界分别需要自己的成本及进展假设。[原始 Tendermint Algorithm 1](https://arxiv.org/abs/1807.04938v3) · [GUC 模型](https://eprint.iacr.org/2006/432)

## 第九阶段 · 模拟器成本

[SimulatorCost.ec](SimulatorCost.ec) 对攻击者激活的转发开销计量。给定攻击者总运行开销 `C_A`、激活预算 `T` 和已编码帧位宽上界 `W`，转发开销至多 `C_A + T(8+2W)`。[PPTGExec.ec](PPTGExec.ec) 证明擦除账本后输出分布与真实端口模型相同，并验证多项式上界。另见 [ResourceCost.ec](ResourceCost.ec) 的本地资源假设及 [SimulatorCostDemo.ec](SimulatorCostDemo.ec) 的回放。原工程第九阶段的统一回归已确认 39 项全部通过。

## 第十阶段 · GST 后的条件终止时间界

| 文件 | 证明或检查 |
| --- | --- |
| [PostGSTLiveness.ec](PostGSTLiveness.ec) | 将进入、提案送达、投票送达、相应超时和决定写成带期限的服务关系。证明成功轮与失败轮界、早期证书分支、轮次前缀累计、配置超时裕量和线性闭式。 |
| [TimedDecisionTrace.ec](TimedDecisionTrace.ec) | 从实际地址化执行提取每次决定的时间、会话、高度、验证者、轮次和值。证明同一请求序列下两世界的日志一致，且满足服务前提时同一决定期限适用于两边。从阶段七的 gossip 检查推出证据包送达期限。 |
| [PostGSTDemo.ec](PostGSTDemo.ec) | 校验两次失败轮的数值界 151 和零失败轮的界 28。重放同一投递前缀，验证按时 gossip 仍可能缺少某个诚实节点的决定。补一次激活后，两世界都在参考时刻 2 前或当时完成三个诚实决定。 |

记 `fail_cost = C_(r-1)+P_r+V_r+C_r+3D`，`success_cost = 4D+C_(r-1)`。从首个满足前提的进入时刻 `t_s` 算起，前面失败轮的成本累加，再加成功轮尾项。若较早出现证书，归纳的不变量另计一次传播延迟 `D`。非负失败轮成本及成功尾项单调性允许用最大等待轮数替代实际成功轮偏移。

阶段十以逐阶段服务义务为假设。阶段七的有限前缀 gossip 可推出原始证据送达，但排空已启用的诚实动作、提议者锁证据条件、首入鲜轮与前轮启动条件，以及完全对齐 Algorithm 1 的时序仍需相应的执行证明。有限演示只检查实际记录的期限与决定。统一回归覆盖此前第九阶段已验证的 39 项。
