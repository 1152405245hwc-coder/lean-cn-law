# AI Agent 接入组织飞书 MCP（`@larksuiteoapi/lark-mcp`）配置指南

> 仅在维护者**已加入 `Lean CN Law` 飞书组织**、且当前 AI 客户端尚未挂载 `lark-mcp` 时按需阅读本文档。所有凭证仅存放于维护者本机配置，**严禁写入公开仓库**。

## 一、前置核查（Agent 可先帮用户自动检测）

1. **确认本地 Node.js 与 `npx` 可用**（需 Node.js v20+）：
   ```sh
   node -v && npx -v
   ```
2. **获取本组织 MCP 应用凭证（零密钥入仓原则）**：
   - 具备权限的维护者可通过私有门户仓库 `lean-cn-law/maintainer-portal`（`gh api repos/lean-cn-law/maintainer-portal/contents/README.md -H "Accept: application/vnd.github.raw+json"`）或飞书内部知识库 **`Lean CN Law · 社区协作与法源知识库`** 中的 **`00_维护者飞书与MCP内部接入指南`** 查看应用 `App ID` 与开放平台入口；
   - `App Secret` 由应用协作者/管理员在飞书开放平台（`open.feishu.cn`）对应应用的「凭证与基础信息」页复制，或向组织 Owner 内部索取。
   - **安全铁律**：绝不将 `App Secret` 或用户 OAuth 令牌写入任何 Git 仓库文件、Issue、PR 或公开文档。

---

## 二、写入本机 AI 客户端 MCP 配置

根据维护者使用的客户端找到对应全局配置文件：

| AI 客户端 | 常见本机 MCP 配置文件位置 |
| :--- | :--- |
| **Antigravity** | `~/.gemini/config/mcp_config.json`（Windows：`%USERPROFILE%\.gemini\config\mcp_config.json`） |
| **Cursor** | `~/.cursor/mcp.json`（或在 Settings → MCP 中添加） |
| **Claude Desktop** | macOS：`~/Library/Application Support/Claude/claude_desktop_config.json`；Windows：`%APPDATA%\Claude\claude_desktop_config.json` |
| **Claude Code / Codex / OpenCode** | 按各自全局 MCP 配置命令或用户级配置文件注册同名 stdio 服务 `lark-mcp` |

在 `mcpServers` 中追加以下配置（**Windows 用 `npx.cmd`，macOS / Linux 改为 `npx`**）：

```json
{
  "mcpServers": {
    "lark-mcp": {
      "command": "npx.cmd",
      "args": [
        "-y",
        "@larksuiteoapi/lark-mcp",
        "mcp",
        "-a",
        "<从内部指南获取的 App ID>",
        "-s",
        "<从飞书开放平台获取的 App Secret>",
        "-d",
        "https://open.feishu.cn",
        "-t",
        "preset.default,preset.base.batch,preset.task.default,preset.calendar.default,drive.v1.file.list,drive.v1.file.createFolder,drive.v1.file.move,drive.v1.file.copy,drive.v1.file.delete,drive.v1.importTask.create,drive.v1.importTask.get,drive.v1.permissionMember.list,wiki.v2.space.list,wiki.v2.space.create,wiki.v2.spaceNode.list,wiki.v2.spaceNode.create,wiki.v2.spaceNode.moveDocsToWiki,wiki.v2.spaceNode.updateTitle,wiki.v2.spaceMember.create,mail.v1.publicMailbox.list,mail.v1.publicMailboxMember.list,mail.v1.publicMailboxMember.create,mail.v1.mailgroup.list,contact.v3.department.list",
        "--oauth",
        "--token-mode",
        "auto"
      ]
    }
  }
}
```

> **为什么使用 `--oauth --token-mode auto`？**
> - 支持以**维护者本人飞书身份（UAT）**读写其有权限的组织知识库、云空间和多维表格，无需每篇文档单独拉机器人；
> - 对仅支持应用身份的接口（如邮件组查询）自动回退为 `tenant_access_token`；
> - 应用已开通 `offline_access`，首次授权后令牌会自动续期。

---

## 三、重启客户端并完成一次性 OAuth 授权（关键避坑）

1. **刷新或重启客户端**：
   - Antigravity：右上角 **Additional Options (`...`) → MCP Servers** 刷新，或重启一次 Antigravity，确认 `lark-mcp` 出现约 50 个工具。
2. **触发并完成首次用户身份授权**：
   - 首次调用用户态工具（例如 `wiki_v2_space_list` 传入 `useUAT: true`）时，`lark-mcp` 会返回一条 **60 秒内有效**的本地授权链接：`http://localhost:3000/authorize?...`。
   - **重要避坑（IDE 内置浏览器拦截回调）**：
     - **请勿在 Antigravity 或 IDE 内置 Webview 浏览器中直接点击该链接**，因为内置浏览器的安全策略会拦截 `https://accounts.feishu.cn` 跳回本机 `http://localhost:3000/callback`；
     - **正确做法**：将链接**复制并手动粘贴到系统外部浏览器（Chrome / Edge / Safari）**的地址栏打开，点击「授权」直到页面显示 **`success, you can close this page now`**。
   - **不要并行发起多个首次 UAT 调用**：每触发一次新授权链接都会立刻作废上一条链接；务必单次触发、60 秒内在外部浏览器完成授权。

---

## 四、最小连通性自检

授权完成后，依次用以下两个只读调用即可确认双向通路畅通：
1. `wiki_v2_space_list`（`params: {"page_size": 10}, useUAT: true`）：应能看到 **`Lean CN Law · 社区协作与法源知识库`**（若看不到，请联系组织 Owner 在知识空间成员设置中为你添加访问权限）。
2. `drive_v1_file_list`（`params: {"page_size": 10}, useUAT: true`）：返回当前用户的云空间文件列表且不报错。

连通后，查阅 [`kb-retrieval.md`](kb-retrieval.md) 按三级渐进协议调用内部知识库。
